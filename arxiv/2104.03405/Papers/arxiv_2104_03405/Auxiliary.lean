module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Rational approximations to
   two irrational numbers", arXiv:2104.03405, https://arxiv.org/abs/2104.03405, DOI:
   https://doi.org/10.2140/moscow.2022.11.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03405.Defs
public import PaperLib.Algebra.ContinuedFractions.Comparison

/-!
# Auxiliary Lemmas for `arXiv:2104.03405v2`

Formalizes Section 2 of Nikita Shulga's paper "Rational approximations to two irrational numbers"
(`arXiv:2104.03405v2`) under standard Lean axioms: continuant-Fibonacci specialization identities,
canonical finite continued fraction uniqueness and convergent-denominator alignment, finiteness of
shared convergent pairs, and the interval-splitting reciprocal bound (`lemma_xd`).

## Main declarations

- `continuant_append_eq_fib`, `cfDenSeq_append_replicate_one`,
  `cfDenSeq_succ_append_replicate_one`, `convDen_append_replicate_one`,
  `convDen_succ_append_replicate_one`: continuant-Fibonacci identities (`\eqref{classic}`).
- `normCFPair`, `normCFPair_def`, `finEvalList_normCFPair`, `finEvalList_eq_iff_norm`,
  `convDen_pair_eq_imp`, `convDen_skip_eq_imp`: canonical finite continued fractions and
  convergent-denominator alignment.
- `lemma_conseq`, `lemma_conseq_one`, `lemma_xd`: shared convergent finiteness and
  interval-splitting reciprocal lower bound (``, ``, ``).

## Source correspondence

- `main.tex` (`arXiv:2104.03405v2`; ``,
  ``, ``, `\eqref{classic}`): all auxiliary results in Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03405

open Filter GenContFract Dynamics

/-! ### Continuant and Fibonacci Identities -/

section ContinuantFibonacci

/-- Appending `k` ones to a nonempty continuant list `u` evaluates via Fibonacci numbers:
`K(u ++ [1, …, 1]) = K(u) * F_{k+1} + K(u.dropLast) * F_k`. -/
theorem continuant_append_eq_fib {R : Type*} [Semiring R] {u : List R} (hu : u ≠ [])
    (k : ℕ) :
    continuant (u ++ List.replicate k (1 : R)) =
      continuant u * Nat.fib (k + 1) + continuant u.dropLast * Nat.fib k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [continuant_append_eq hu (by simp), List.tail_replicate, Nat.add_sub_cancel,
      continuant_replicate_one (m + 1), continuant_replicate_one m]

/-- If `a (n + i) = 1` for `1 ≤ i ≤ k` (`1 ≤ n`), then
`cfDenSeq a (n + k) = cfDenSeq a n * Nat.fib (k + 1) + cfDenSeq a (n - 1) * Nat.fib k`. -/
theorem cfDenSeq_append_replicate_one (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (h1 : ∀ i, 1 ≤ i → i ≤ k → a (n + i) = 1) :
    cfDenSeq a (n + k) =
      cfDenSeq a n * Nat.fib (k + 1) + cfDenSeq a (n - 1) * Nat.fib k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  set u : List ℕ := (List.range (m + 1)).map fun i ↦ a (i + 1)
  have hu_ne : u ≠ [] := by simp [u]
  have hu_drop : u.dropLast = (List.range m).map fun i ↦ a (i + 1) := by simp [u, List.range_succ]
  have hrep : (List.range k).map (fun i ↦ a (m + 1 + i + 1)) = List.replicate k 1 := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hik : i < k := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    simpa [Nat.add_assoc] using h1 (i + 1) (by omega) (by omega)
  have hsplit : (List.range (m + 1 + k)).map (fun i ↦ a (i + 1)) = u ++ List.replicate k 1 := by
    rw [List.range_add, List.map_append, List.map_map, ← hrep]; rfl
  rw [cfDenSeq_eq_continuant, cfDenSeq_eq_continuant, cfDenSeq_eq_continuant, hsplit,
    continuant_append_eq_fib hu_ne k, hu_drop]
  simp [u]

/-- Shifted continuant-Fibonacci identity: if `a (n + 1 + i) = 1` for `1 ≤ i ≤ k`, then
`cfDenSeq a (n + 1 + k) = cfDenSeq a (n + 1) * Nat.fib (k + 1) + cfDenSeq a n * Nat.fib k`. -/
theorem cfDenSeq_succ_append_replicate_one (a : ℕ → ℕ) (n k : ℕ)
    (h1 : ∀ i, 1 ≤ i → i ≤ k → a (n + 1 + i) = 1) :
    cfDenSeq a (n + 1 + k) =
      cfDenSeq a (n + 1) * Nat.fib (k + 1) + cfDenSeq a n * Nat.fib k :=
  cfDenSeq_append_replicate_one a (by omega) k h1

/-- Convergent-denominator Fibonacci identity for `1 ≤ n`: if `cfPartQuotNat ξ (n + i) = 1`
for `1 ≤ i ≤ k`, then `q_{n+k}(ξ) = q_n(ξ) F_{k+1} + q_{n-1}(ξ) F_k`. -/
theorem convDen_append_replicate_one (ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (h1 : ∀ i, 1 ≤ i → i ≤ k → cfPartQuotNat ξ (n + i) = 1) :
    convDen ξ (n + k) =
      convDen ξ n * Nat.fib (k + 1) + convDen ξ (n - 1) * Nat.fib k := by
  rw [convDen_def, convDen_def, convDen_def, ← cfDenSeq_def, ← cfDenSeq_def, ← cfDenSeq_def]
  exact cfDenSeq_append_replicate_one (cfPartQuotNat ξ) hn k h1

/-- Shifted convergent-denominator Fibonacci identity matching `q_{n+k+1} = q_{n+1} F_{k+1} +
q_n F_k` when `cfPartQuotNat ξ (n + 1 + i) = 1` for `1 ≤ i ≤ k`. -/
theorem convDen_succ_append_replicate_one (ξ : ℝ) (n k : ℕ)
    (h1 : ∀ i, 1 ≤ i → i ≤ k → cfPartQuotNat ξ (n + 1 + i) = 1) :
    convDen ξ (n + 1 + k) =
      convDen ξ (n + 1) * Nat.fib (k + 1) + convDen ξ n * Nat.fib k :=
  convDen_append_replicate_one ξ (by omega) k h1

end ContinuantFibonacci

/-! ### Canonical Finite Continued Fractions and Convergent Alignment -/

section CanonicalFiniteCF

/-- Canonical normal form `(z', l')` of `[z; l]` eliminating any trailing `1` via
`[z; 1] = [z + 1]` and `[z; …, c, 1] = [z; …, c + 1]`. -/
def normCFPair (z : ℤ) (l : List ℕ) : ℤ × List ℕ :=
  match l.reverse with
  | [] => (z, [])
  | b :: rest =>
    if b = 1 then
      match rest with
      | [] => (z + 1, [])
      | c :: tail => (z, tail.reverse ++ [c + 1])
    else (z, l)

/-- Definitional equation for `normCFPair`. -/
theorem normCFPair_def (z : ℤ) (l : List ℕ) :
    normCFPair z l =
      match l.reverse with
      | [] => (z, [])
      | b :: rest =>
        if b = 1 then
          match rest with
          | [] => (z + 1, [])
          | c :: tail => (z, tail.reverse ++ [c + 1])
        else (z, l) := by rfl

/-- Normalization preserves `finEvalList`: `finEvalList (normCFPair z l).1 (normCFPair z l).2 =
finEvalList z l`. -/
theorem finEvalList_normCFPair (z : ℤ) (l : List ℕ) :
    finEvalList (normCFPair z l).1 (normCFPair z l).2 = finEvalList z l := by
  rw [normCFPair_def]
  rcases hrev : l.reverse with _ | ⟨b, rest⟩
  · have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
    subst hl; rfl
  · by_cases hb : b = 1
    · subst hb
      rcases rest with _ | ⟨c, tail⟩
      · have hl : l = [1] := by simpa using congrArg List.reverse hrev
        subst hl; simp [finEvalList_cons, finEvalList_nil]
      · have hl : l = tail.reverse ++ [c, 1] := by simpa using congrArg List.reverse hrev
        simp only [ite_true]; conv_rhs => rw [hl]
        exact (finEvalList_append_collapse z tail.reverse c).symm
    · simp [hb]

private lemma normCFPair_one_le {z : ℤ} {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    ∀ b ∈ (normCFPair z l).2, 1 ≤ b := by
  rw [normCFPair_def]
  rcases hrev : l.reverse with _ | ⟨b, rest⟩
  · simp
  · by_cases hb : b = 1
    · subst hb; rcases rest with _ | ⟨c, tail⟩
      · simp
      · simp only [ite_true, List.mem_append, List.mem_reverse, List.mem_singleton]
        rintro x (hx | rfl)
        · exact hl x (List.mem_reverse.mp (hrev ▸ by simp [hx]))
        · omega
    · simpa [hb] using hl

private lemma normCFPair_getLast {z : ℤ} {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    ∀ h : (normCFPair z l).2 ≠ [], 2 ≤ (normCFPair z l).2.getLast h := by
  rw [normCFPair_def]
  rcases hrev : l.reverse with _ | ⟨b, rest⟩
  · simp
  · by_cases hb : b = 1
    · subst hb; rcases rest with _ | ⟨c, tail⟩
      · simp
      · intro _; simp only [ite_true, List.getLast_append_singleton]
        have hc := hl c (List.mem_reverse.mp (hrev ▸ by simp)); omega
    · intro hne; simp only [hb, ite_false] at hne ⊢
      have hl' : l = rest.reverse ++ [b] := by simpa using congrArg List.reverse hrev
      have hb1 := hl b (List.mem_reverse.mp (hrev ▸ by simp))
      have hlast : l.getLast hne = b := by simp [hl']
      rw [hlast]; omega

private lemma finEvalList_zero_pos {l : List ℕ} (hne : l ≠ []) (hl : ∀ b ∈ l, 1 ≤ b) :
    0 < finEvalList 0 l := by
  rw [finEvalList_def, Int.cast_zero, zero_add]
  exact finEvalTail_pos_of_ne_nil (by simpa using hne) fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact Nat.cast_pos.mpr (hl b hb)

private lemma finEvalList_zero_bounds {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ b ∈ l, 1 ≤ b) (hlast : 2 ≤ l.getLast hne) :
    0 < finEvalList 0 l ∧ finEvalList 0 l < 1 := by
  refine ⟨finEvalList_zero_pos hne hl, ?_⟩
  rcases l with _ | ⟨b, _ | ⟨c, tail⟩⟩
  · exact absurd rfl hne
  · simp only [List.getLast_singleton] at hlast
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hlast
    rw [finEvalList_cons, finEvalList_nil, Int.cast_zero, zero_add, Int.cast_natCast]
    exact lt_of_le_of_lt (inv_anti₀ (by norm_num) hb2) (by norm_num)
  · have htail_pos := finEvalList_zero_pos (List.cons_ne_nil c tail) fun d hd ↦
      hl d (List.mem_cons_of_mem b hd)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hl b List.mem_cons_self
    rw [finEvalList_cons, finEvalList_eq_add (b : ℤ) (c :: tail), Int.cast_zero, zero_add,
      Int.cast_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma floor_finEvalList_of_canon {z : ℤ} {l : List ℕ}
    (hl : ∀ b ∈ l, 1 ≤ b) (hlast : ∀ h : l ≠ [], 2 ≤ l.getLast h) :
    ⌊finEvalList z l⌋ = z := by
  by_cases hne : l = []
  · subst hne; simp
  · obtain ⟨h0, h1⟩ := finEvalList_zero_bounds hne hl (hlast hne)
    rw [finEvalList_eq_add, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨h0.le, h1⟩, add_zero]

private lemma finEvalList_eq_of_canon {z₁ z₂ : ℤ} {l₁ l₂ : List ℕ}
    (hl₁ : ∀ b ∈ l₁, 1 ≤ b) (hl₂ : ∀ b ∈ l₂, 1 ≤ b)
    (hlast₁ : ∀ h : l₁ ≠ [], 2 ≤ l₁.getLast h)
    (hlast₂ : ∀ h : l₂ ≠ [], 2 ≤ l₂.getLast h)
    (heq : finEvalList z₁ l₁ = finEvalList z₂ l₂) :
    z₁ = z₂ ∧ l₁ = l₂ := by
  induction l₁ generalizing z₁ z₂ l₂ with
  | nil =>
    have hz : z₁ = z₂ := (floor_finEvalList_of_canon hl₁ hlast₁).symm.trans
      ((congrArg Int.floor heq).trans (floor_finEvalList_of_canon hl₂ hlast₂))
    subst hz; refine ⟨rfl, ?_⟩
    rcases l₂ with _ | ⟨b₂, rest₂⟩
    · rfl
    · have h0 := (finEvalList_zero_bounds (List.cons_ne_nil b₂ rest₂) hl₂ (hlast₂ _)).1
      rw [finEvalList_nil, finEvalList_eq_add] at heq; linarith
  | cons b₁ rest₁ ih =>
    have hz : z₁ = z₂ := (floor_finEvalList_of_canon hl₁ hlast₁).symm.trans
      ((congrArg Int.floor heq).trans (floor_finEvalList_of_canon hl₂ hlast₂))
    subst hz
    rcases l₂ with _ | ⟨b₂, rest₂⟩
    · have h0 := (finEvalList_zero_bounds (List.cons_ne_nil b₁ rest₁) hl₁ (hlast₁ _)).1
      rw [finEvalList_nil, finEvalList_eq_add] at heq; linarith
    · rw [finEvalList_cons, finEvalList_cons, add_right_inj, inv_inj] at heq
      obtain ⟨hbz, hreq⟩ := ih (fun b hb ↦ hl₁ b (List.mem_cons_of_mem b₁ hb))
        (fun b hb ↦ hl₂ b (List.mem_cons_of_mem b₂ hb))
        (fun h ↦ by simpa [List.getLast_cons h] using hlast₁ (List.cons_ne_nil b₁ rest₁))
        (fun h ↦ by simpa [List.getLast_cons h] using hlast₂ (List.cons_ne_nil b₂ rest₂)) heq
      exact ⟨rfl, by rw [Int.ofNat.inj hbz, hreq]⟩

/-- Canonical uniqueness of finite regular continued fractions after trailing-`1` collapse. -/
theorem finEvalList_eq_iff_norm {z₁ z₂ : ℤ} {l₁ l₂ : List ℕ}
    (hl₁ : ∀ b ∈ l₁, 1 ≤ b) (hl₂ : ∀ b ∈ l₂, 1 ≤ b) :
    finEvalList z₁ l₁ = finEvalList z₂ l₂ ↔ normCFPair z₁ l₁ = normCFPair z₂ l₂ := by
  constructor
  · intro heq
    rw [← finEvalList_normCFPair z₁ l₁, ← finEvalList_normCFPair z₂ l₂] at heq
    obtain ⟨h1, h2⟩ := finEvalList_eq_of_canon (normCFPair_one_le hl₁) (normCFPair_one_le hl₂)
      (normCFPair_getLast hl₁) (normCFPair_getLast hl₂) heq
    exact Prod.ext h1 h2
  · intro heq
    rw [← finEvalList_normCFPair z₁ l₁, ← finEvalList_normCFPair z₂ l₂, heq]

private lemma revRangePart_reverse (a : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map fun i ↦ a (k - i)).reverse = (List.range k).map fun i ↦ a (i + 1) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hik : i < k := by simpa using hi
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range]; congr 1; omega

private lemma map_range_eq_imp {f g : ℕ → ℕ} {n m : ℕ}
    (h : (List.range n).map f = (List.range m).map g) :
    n = m ∧ ∀ i, i < n → f i = g i := by
  have hlen : n = m := by simpa using congrArg List.length h
  refine ⟨hlen, fun i hi ↦ ?_⟩
  have hget := congrArg (fun l : List ℕ ↦ l[i]?) h
  have him : i < m := hlen ▸ hi
  simpa [hi, him] using hget

private lemma normCFPair_revRangePart_reverse_of_two_le (z : ℤ) (a : ℕ → ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    (normCFPair z ((List.range k).map fun i ↦ a (k - i))).1 = z ∧
      (normCFPair z ((List.range k).map fun i ↦ a (k - i))).2.reverse =
        if a 1 = 1 then (a 2 + 1) :: (List.range (k - 2)).map fun i ↦ a (i + 3)
        else a 1 :: a 2 :: (List.range (k - 2)).map fun i ↦ a (i + 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, normCFPair_def]
  have hrev : ((List.range (m + 2)).map fun i ↦ a (m + 2 - i)).reverse =
      a 1 :: a 2 :: (List.range m).map fun i ↦ a (i + 3) := by
    rw [revRangePart_reverse, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [hrev]
  by_cases ha1 : a 1 = 1
  · simp [ha1]
  · simp [ha1, hrev]

private lemma map_range_cons_shift_eq {a b : ℕ → ℕ} {p q : ℕ}
    (hmap : a 2 :: (List.range p).map (fun i ↦ a (i + 3)) =
      (List.range q).map (fun i ↦ b (i + 3))) :
    q = p + 1 ∧ ∀ k, 2 ≤ k → k ≤ p + 2 → a k = b (k + 1) := by
  have hlen : p + 1 = q := by simpa using congrArg List.length hmap
  refine ⟨hlen.symm, fun k hk2 hkp ↦ ?_⟩
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · have h0 := congrArg (fun l : List ℕ ↦ l[0]?) hmap
    have hq0 : 0 < q := by omega
    simpa [hq0] using h0
  · have hget := congrArg (fun l : List ℕ ↦ l[k - 2]?) hmap
    have h1 : k - 3 < p := by omega
    have h2 : k - 2 < q := by omega
    have h3 : (a 2 :: (List.range p).map fun i ↦ a (i + 3))[k - 2]? =
        some (a (k - 3 + 3)) := by
      rw [show k - 2 = (k - 3) + 1 by omega, List.getElem?_cons_succ]; simp [h1]
    simp only [List.getElem?_eq_getElem, List.length_map, List.length_range, h2,
      List.getElem_map, List.getElem_range] at hget
    rw [h3, Option.some.injEq] at hget
    rwa [show k - 3 + 3 = k by omega, show k - 2 + 3 = k + 1 by omega] at hget

private lemma normCFPair_revRangePart_eq_of_two_le {z₁ z₂ : ℤ} {a b : ℕ → ℕ} {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (heq : normCFPair z₁ ((List.range n).map fun i ↦ a (n - i)) =
      normCFPair z₂ ((List.range m).map fun i ↦ b (m - i))) :
    z₁ = z₂ ∧
      ((n = m ∧ ∀ k, 1 ≤ k → k ≤ n → a k = b k) ∨
       (m = n + 1 ∧ b 1 = 1 ∧ a 1 = b 2 + 1 ∧ ∀ k, 2 ≤ k → k ≤ n → a k = b (k + 1)) ∨
       (n = m + 1 ∧ a 1 = 1 ∧ b 1 = a 2 + 1 ∧ ∀ k, 2 ≤ k → k ≤ m → b k = a (k + 1))) := by
  obtain ⟨hza, hra⟩ := normCFPair_revRangePart_reverse_of_two_le z₁ a hn
  obtain ⟨hzb, hrb⟩ := normCFPair_revRangePart_reverse_of_two_le z₂ b hm
  have hz : z₁ = z₂ := hza.symm.trans ((congrArg Prod.fst heq).trans hzb)
  have hr : (normCFPair z₁ ((List.range n).map fun i ↦ a (n - i))).2.reverse =
      (normCFPair z₂ ((List.range m).map fun i ↦ b (m - i))).2.reverse :=
    congrArg (List.reverse ∘ Prod.snd) heq
  rw [hra, hrb] at hr; refine ⟨hz, ?_⟩
  by_cases ha1 : a 1 = 1 <;> by_cases hb1 : b 1 = 1
  · simp only [ha1, hb1, ite_true, List.cons.injEq] at hr
    obtain ⟨h2, hmap⟩ := hr; obtain ⟨hlen, hi⟩ := map_range_eq_imp hmap
    refine Or.inl ⟨by omega, fun k hk1 hkn ↦ ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact ha1.trans hb1.symm
    · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
      · omega
      · simpa [Nat.sub_add_cancel hk3] using hi (k - 3) (by omega)
  · simp only [ha1, hb1, ite_true, ite_false, List.cons.injEq] at hr
    obtain ⟨hb1', hmap⟩ := hr
    obtain ⟨hq, hk⟩ := map_range_cons_shift_eq hmap.symm
    exact Or.inr (Or.inr ⟨by omega, ha1, hb1'.symm, fun k hk2 hkm ↦ hk k hk2 (by omega)⟩)
  · simp only [ha1, hb1, ite_false, ite_true, List.cons.injEq] at hr
    obtain ⟨ha1', hmap⟩ := hr
    obtain ⟨hq, hk⟩ := map_range_cons_shift_eq hmap
    exact Or.inr (Or.inl ⟨by omega, hb1, ha1', fun k hk2 hkn ↦ hk k hk2 (by omega)⟩)
  · simp only [ha1, hb1, ite_false, List.cons.injEq] at hr
    obtain ⟨h1, h2, hmap⟩ := hr; obtain ⟨hlen, hi⟩ := map_range_eq_imp hmap
    refine Or.inl ⟨by omega, fun k hk1 hkn ↦ ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact h1
    · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
      · exact h2
      · simpa [Nat.sub_add_cancel hk3] using hi (k - 3) (by omega)

private lemma two_le_convDen_of_two_le {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ convDen ξ k := by
  have h2 : 2 ≤ convDen ξ 2 := by
    rw [convDen_add_two, convDen_one, convDen_zero]
    have h1 := one_le_cfPartQuotNat_succ hξ 0
    have h2' := one_le_cfPartQuotNat_succ hξ 1
    nlinarith
  exact h2.trans (convDen_mono hξ hk)

private lemma convDen_div_prev_eq_finEvalList {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (convDen ξ (n + 1) : ℝ) / convDen ξ n =
      finEvalList (cfPartQuotNat ξ (n + 1) : ℤ)
        ((List.range n).map fun i ↦ cfPartQuotNat ξ (n - i)) := by
  rw [convDen_def, convDen_def, ← cfDenSeq_def, ← cfDenSeq_def]
  have h := cfDenSeq_div_prev_eq_finEvalList (a := cfPartQuotNat ξ) (n := n + 1) (by omega)
    fun j hj _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact one_le_cfPartQuotNat_succ hξ m
  simpa using h

private lemma revRangePart_one_le {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ∀ c ∈ (List.range n).map fun i ↦ cfPartQuotNat ξ (n - i), 1 ≤ c := by
  rintro c hc; rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  have hin : i < n := List.mem_range.mp hi
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - i ≠ 0)
  rw [hm]; exact one_le_cfPartQuotNat_succ hξ m

private lemma convDen_eq_one_imp {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ}
    (hk : convDen ξ k = 1) : k = 0 ∨ (k = 1 ∧ cfPartQuotNat ξ 1 = 1) := by
  by_cases hk2 : 2 ≤ k
  · have := two_le_convDen_of_two_le hξ hk2; omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, by simpa [convDen_one] using hk⟩

private lemma convDen_pair_eq_imp_small {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n m : ℕ} (h0 : convDen α n = convDen β m) (h1 : convDen α (n + 1) = convDen β (m + 1))
    (hn1 : n ≤ 1) :
    (n = m ∧ ∀ k, 1 ≤ k → k ≤ n + 1 → cfPartQuotNat α k = cfPartQuotNat β k) ∨
      (m = n + 1 ∧ cfPartQuotNat β 1 = 1 ∧ cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1 ∧
        ∀ k, 2 ≤ k → k ≤ n + 1 → cfPartQuotNat α k = cfPartQuotNat β (k + 1)) ∨
      (n = m + 1 ∧ cfPartQuotNat α 1 = 1 ∧ cfPartQuotNat β 1 = cfPartQuotNat α 2 + 1 ∧
        ∀ k, 2 ≤ k → k ≤ m + 1 → cfPartQuotNat β k = cfPartQuotNat α (k + 1)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
  · rw [convDen_zero] at h0
    rcases convDen_eq_one_imp hβ h0.symm with rfl | ⟨rfl, hb1⟩
    · simp only [Nat.zero_add, convDen_one] at h1
      exact Or.inl ⟨rfl, fun k hk1 hkl ↦ (show k = 1 by omega) ▸ h1⟩
    · simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 by rfl, convDen_one, convDen_add_two,
        convDen_zero, hb1, mul_one] at h1
      exact Or.inr (Or.inl ⟨rfl, hb1, h1, fun k hk2 hk1 ↦ by omega⟩)
  · by_cases ha1 : cfPartQuotNat α 1 = 1
    · rw [convDen_one, ha1] at h0
      rcases convDen_eq_one_imp hβ h0.symm with rfl | ⟨rfl, hb1⟩
      · simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 by rfl, convDen_add_two, convDen_one,
          convDen_zero, ha1, mul_one] at h1
        exact Or.inr (Or.inr ⟨rfl, ha1, h1.symm, fun k hk2 hk1 ↦ by omega⟩)
      · simp only [show (1 + 1 : ℕ) = 2 by rfl, convDen_add_two, Nat.zero_add, convDen_one,
          convDen_zero, ha1, hb1, mul_one] at h1
        exact Or.inl ⟨rfl, fun k hk1 hk2 ↦ (eq_or_lt_of_le hk1).elim
          (fun h ↦ h ▸ (ha1.trans hb1.symm)) (fun _ ↦ (show k = 2 by omega) ▸ by omega)⟩
    · have ha1_pos : 1 ≤ cfPartQuotNat α 1 := one_le_cfPartQuotNat_succ hα 0
      have hm1 : 1 ≤ m := by
        by_contra hm0; rw [show m = 0 by omega, convDen_one, convDen_zero] at h0; omega
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp only [show (1 + 1 : ℕ) = 2 by rfl, convDen_add_two, Nat.zero_add, convDen_one,
          convDen_zero] at h0 h1
        rw [h0] at h1
        have h2 := Nat.eq_of_mul_eq_mul_right (one_le_cfPartQuotNat_succ hβ 0)
          (Nat.add_right_cancel h1)
        exact Or.inl ⟨rfl, fun k hk1 hk2 ↦
          (eq_or_lt_of_le hk1).elim (fun h ↦ h ▸ h0) (fun _ ↦ (show k = 2 by omega) ▸ h2)⟩
      · have hnorm : normCFPair (cfPartQuotNat α 2 : ℤ) [cfPartQuotNat α 1] =
            normCFPair (cfPartQuotNat β (m + 1) : ℤ)
              ((List.range m).map fun i ↦ cfPartQuotNat β (m - i)) := by
          rw [← finEvalList_eq_iff_norm
            (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact ha1_pos)
            (revRangePart_one_le hβ m)]
          have hq : (convDen α (1 + 1) : ℝ) / convDen α 1 =
              (convDen β (m + 1) : ℝ) / convDen β m := by rw [h0, h1]
          rw [convDen_div_prev_eq_finEvalList hα 1, convDen_div_prev_eq_finEvalList hβ m] at hq
          simpa [List.range_one] using hq
        obtain ⟨hz, hr⟩ := normCFPair_revRangePart_reverse_of_two_le
          (cfPartQuotNat β (m + 1) : ℤ) (cfPartQuotNat β) hm2
        have hlen := congrArg (fun p : ℤ × List ℕ ↦ p.2.reverse.length) hnorm
        have hlen1 : (normCFPair (cfPartQuotNat α 2 : ℤ) [cfPartQuotNat α 1]).2.reverse.length =
            1 := by simp [normCFPair_def, ha1]
        rw [hlen1, hr] at hlen
        by_cases hb1 : cfPartQuotNat β 1 = 1
        · simp only [hb1, ite_true, List.length_cons, List.length_map, List.length_range] at hlen
          have hm_eq : m = 2 := by omega
          subst hm_eq
          rw [convDen_one, convDen_add_two, convDen_one, convDen_zero, hb1, mul_one] at h0
          have h2 : cfPartQuotNat α 2 = cfPartQuotNat β 3 := Int.ofNat.inj <| by
            simpa [normCFPair_def, ha1] using (congrArg Prod.fst hnorm).trans hz
          exact Or.inr (Or.inl ⟨rfl, hb1, h0, fun k hk2 hk1 ↦ (show k = 2 by omega) ▸ h2⟩)
        · simp only [hb1, ite_false, List.length_cons, List.length_map, List.length_range] at hlen
          omega

/-- Exact partial-quotient alignment from matching consecutive convergent denominators
`(convDen α n, convDen α (n + 1)) = (convDen β m, convDen β (m + 1))`. -/
theorem convDen_pair_eq_imp {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {n m : ℕ}
    (h0 : convDen α n = convDen β m) (h1 : convDen α (n + 1) = convDen β (m + 1)) :
    (n = m ∧ ∀ k, 1 ≤ k → k ≤ n + 1 → cfPartQuotNat α k = cfPartQuotNat β k) ∨
      (m = n + 1 ∧ cfPartQuotNat β 1 = 1 ∧ cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1 ∧
        ∀ k, 2 ≤ k → k ≤ n + 1 → cfPartQuotNat α k = cfPartQuotNat β (k + 1)) ∨
      (n = m + 1 ∧ cfPartQuotNat α 1 = 1 ∧ cfPartQuotNat β 1 = cfPartQuotNat α 2 + 1 ∧
        ∀ k, 2 ≤ k → k ≤ m + 1 → cfPartQuotNat β k = cfPartQuotNat α (k + 1)) := by
  by_cases hn1 : n ≤ 1
  · exact convDen_pair_eq_imp_small hα hβ h0 h1 hn1
  · by_cases hm1 : m ≤ 1
    · rcases convDen_pair_eq_imp_small hβ hα h0.symm h1.symm hm1 with
        ⟨rfl, hk⟩ | ⟨rfl, hb1, ha1, hk⟩ | ⟨rfl, ha1, hb1, hk⟩
      · exact Or.inl ⟨rfl, fun k hk1 hkl ↦ (hk k hk1 hkl).symm⟩
      · exact Or.inr (Or.inr ⟨rfl, hb1, ha1, hk⟩)
      · exact Or.inr (Or.inl ⟨rfl, ha1, hb1, hk⟩)
    · have hnorm : normCFPair (cfPartQuotNat α (n + 1) : ℤ)
            ((List.range n).map fun i ↦ cfPartQuotNat α (n - i)) =
          normCFPair (cfPartQuotNat β (m + 1) : ℤ)
            ((List.range m).map fun i ↦ cfPartQuotNat β (m - i)) := by
        rw [← finEvalList_eq_iff_norm (revRangePart_one_le hα n) (revRangePart_one_le hβ m)]
        have hq : (convDen α (n + 1) : ℝ) / convDen α n =
            (convDen β (m + 1) : ℝ) / convDen β m := by rw [h0, h1]
        rwa [convDen_div_prev_eq_finEvalList hα n, convDen_div_prev_eq_finEvalList hβ m] at hq
      obtain ⟨hz, hcases⟩ := normCFPair_revRangePart_eq_of_two_le (by omega) (by omega) hnorm
      have hlast : cfPartQuotNat α (n + 1) = cfPartQuotNat β (m + 1) := Int.ofNat.inj hz
      rcases hcases with ⟨rfl, hk⟩ | ⟨rfl, hb1, ha1, hk⟩ | ⟨rfl, ha1, hb1, hk⟩
      · exact Or.inl ⟨rfl, fun k hk1 hkl ↦
          (eq_or_lt_of_le hkl).elim (fun h ↦ h ▸ hlast) (fun h ↦ hk k hk1 (by omega))⟩
      · exact Or.inr (Or.inl ⟨rfl, hb1, ha1, fun k hk2 hkl ↦
          (eq_or_lt_of_le hkl).elim (fun h ↦ h ▸ hlast) (fun h ↦ hk k hk2 (by omega))⟩)
      · exact Or.inr (Or.inr ⟨rfl, ha1, hb1, fun k hk2 hkl ↦
          (eq_or_lt_of_le hkl).elim (fun h ↦ h ▸ hlast.symm) (fun h ↦ hk k hk2 (by omega))⟩)

/-- Exact partial-quotient alignment from matching skip-one convergent denominators
`(convDen α n, convDen α (n + 2)) = (convDen β (m + 1), convDen β (m + 2))` with
`cfPartQuotNat α (n + 2) = 1`. -/
theorem convDen_skip_eq_imp {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (h0 : convDen α n = convDen β (m + 1))
    (h2 : convDen α (n + 2) = convDen β (m + 2)) (ha : cfPartQuotNat α (n + 2) = 1) :
    cfPartQuotNat α (n + 1) + 1 = cfPartQuotNat β (m + 2) ∧
      ((n = m + 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfPartQuotNat α k = cfPartQuotNat β k) ∨
       (n = m ∧ cfPartQuotNat β 1 = 1 ∧ cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1 ∧
          ∀ k, 2 ≤ k → k ≤ n → cfPartQuotNat α k = cfPartQuotNat β (k + 1)) ∨
       (n = m + 2 ∧ cfPartQuotNat α 1 = 1 ∧ cfPartQuotNat β 1 = cfPartQuotNat α 2 + 1 ∧
          ∀ k, 2 ≤ k → k ≤ m + 1 → cfPartQuotNat β k = cfPartQuotNat α (k + 1))) := by
  have hdiv : finEvalList ((cfPartQuotNat α (n + 1) : ℤ) + 1)
        ((List.range n).map fun i ↦ cfPartQuotNat α (n - i)) =
      finEvalList (cfPartQuotNat β (m + 2) : ℤ)
        ((List.range (m + 1)).map fun i ↦ cfPartQuotNat β (m + 1 - i)) := by
    have hq_pos : (convDen α n : ℝ) ≠ 0 := by have := one_le_convDen hα n; positivity
    have hrec : convDen α (n + 2) = convDen α (n + 1) + convDen α n := by
      rw [convDen_add_two, ha, one_mul]
    have hrat : (convDen α (n + 1) : ℝ) / convDen α n + 1 =
        (convDen β (m + 2) : ℝ) / convDen β (m + 1) := by
      rw [← h0, ← h2, hrec]; push_cast; field_simp [hq_pos]
    rw [convDen_div_prev_eq_finEvalList hα n, convDen_div_prev_eq_finEvalList hβ (m + 1)] at hrat
    rw [finEvalList_eq_add ((cfPartQuotNat α (n + 1) : ℤ) + 1), Int.cast_add, Int.cast_one,
      add_right_comm, ← finEvalList_eq_add]
    simpa [Nat.add_assoc] using hrat
  have hnorm : normCFPair ((cfPartQuotNat α (n + 1) : ℤ) + 1)
        ((List.range n).map fun i ↦ cfPartQuotNat α (n - i)) =
      normCFPair (cfPartQuotNat β (m + 2) : ℤ)
        ((List.range (m + 1)).map fun i ↦ cfPartQuotNat β (m + 1 - i)) :=
    (finEvalList_eq_iff_norm (revRangePart_one_le hα n) (revRangePart_one_le hβ (m + 1))).mp hdiv
  obtain ⟨hz, hcases⟩ := normCFPair_revRangePart_eq_of_two_le hn (by omega) hnorm
  refine ⟨by exact_mod_cast hz, ?_⟩
  rcases hcases with ⟨rfl, hk⟩ | ⟨hm1, hb1, ha1, hk⟩ | ⟨hn2, ha1, hb1, hk⟩
  · exact Or.inl ⟨rfl, hk⟩
  · exact Or.inr (Or.inl ⟨by omega, hb1, ha1, hk⟩)
  · exact Or.inr (Or.inr ⟨by omega, ha1, hb1, hk⟩)

end CanonicalFiniteCF

/-! ### Finiteness of Shared Convergent Denominator Pairs -/

section FinitenessLemmas

private lemma finite_subset_proj_lt {f : ℕ × ℕ → ℕ} {S : Set (ℕ × ℕ)} (hinj : Set.InjOn f S)
    (K : ℕ) : {nm ∈ S | f nm < K}.Finite :=
  Set.Finite.of_finite_image
    ((Set.finite_lt_nat K).subset (by rintro _ ⟨_, ⟨_, h⟩, rfl⟩; exact h))
    (hinj.mono fun _ h ↦ h.1)

private lemma exists_fst_ge_of_infinite {S : Set (ℕ × ℕ)} (hinf : S.Infinite)
    (hinj : Set.InjOn Prod.fst S) (K : ℕ) : ∃ nm ∈ S, K ≤ nm.1 := by
  obtain ⟨nm, hnm, hnot⟩ := (hinf.sdiff (finite_subset_proj_lt hinj K)).nonempty
  refine ⟨nm, hnm, ?_⟩; by_contra hlt; exact hnot ⟨hnm, by omega⟩

private lemma fract_eq_of_partQuot_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (h : ∀ k, 1 ≤ k → cfPartQuotNat α k = cfPartQuotNat β k) :
    Int.fract α = Int.fract β := by
  have hdig : cfDigit (Int.fract α) = cfDigit (Int.fract β) := by
    ext k; rcases k with _ | m
    · simp [cfDigit_zero]
    · rw [cfDigit_fract_eq_cfPartQuotNat α (by omega), cfDigit_fract_eq_cfPartQuotNat β (by omega)]
      exact h (m + 1) (by omega)
  rw [fract_eq_infEvalInt_cfDigit hα, fract_eq_infEvalInt_cfDigit hβ, hdig]

private lemma cfDigit_fract_one_le {ξ : ℝ} (hξ : Irrational ξ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ cfDigit (Int.fract ξ) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [cfDigit_fract_eq_cfPartQuotNat ξ hi]; exact one_le_cfPartQuotNat_succ hξ m

private lemma fract_add_fract_eq_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hb1 : cfPartQuotNat β 1 = 1) (ha1 : cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1)
    (hshift : ∀ k, 2 ≤ k → cfPartQuotNat α k = cfPartQuotNat β (k + 1)) :
    Int.fract α + Int.fract β = 1 := by
  set a := cfDigit (Int.fract α); set b := cfDigit (Int.fract β)
  have ha_ge : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ hi ↦ cfDigit_fract_one_le hα hi
  have hb_ge : ∀ i, 1 ≤ i → 1 ≤ b i := fun _ hi ↦ cfDigit_fract_one_le hβ hi
  have ha1' : a 1 = b 2 + 1 := by
    dsimp only [a, b]
    rwa [cfDigit_fract_eq_cfPartQuotNat α le_rfl, cfDigit_fract_eq_cfPartQuotNat β (by omega)]
  have hb1' : b 1 = 1 := by dsimp only [b]; rwa [cfDigit_fract_eq_cfPartQuotNat β le_rfl]
  have hsh : ∀ i, 1 ≤ i → a (i + 1) = b (i + 2) := fun i hi ↦ by
    dsimp only [a, b]
    rw [cfDigit_fract_eq_cfPartQuotNat α (by omega), cfDigit_fract_eq_cfPartQuotNat β (by omega)]
    exact hshift (i + 1) (by omega)
  let t : ℝ := infEvalInt 0 (fun i ↦ b (i + 2))
  have ha_tail : infEvalInt 0 (fun i ↦ a (i + 1)) = t := by
    rw [infEvalInt_def, show finEvalInt 0 (fun i ↦ a (i + 1)) = finEvalInt 0 (fun i ↦ b (i + 2))
      from funext fun n ↦ finEvalInt_congr 0 fun j hj _ ↦ hsh j hj, ← infEvalInt_def]
  have ht_pos : 0 < t := infEvalInt_zero_pos fun i hi ↦ hb_ge (i + 2) (by omega)
  have hb2_pos : (0 : ℝ) < b 2 := Nat.cast_pos.mpr (hb_ge 2 (by omega))
  have hx : Int.fract α = ((b 2 : ℝ) + 1 + t)⁻¹ := by
    rw [fract_eq_infEvalInt_cfDigit hα, infEvalInt_eq_add_inv 0 ha_ge,
      infEvalInt_eq_add (a 1 : ℤ) fun i hi ↦ ha_ge (i + 1) (by omega), ha_tail, ha1']
    push_cast; ring
  have hy_tail : infEvalInt 0 (fun i ↦ b (i + 1)) = ((b 2 : ℝ) + t)⁻¹ := by
    rw [infEvalInt_eq_add_inv 0 fun i hi ↦ hb_ge (i + 1) (by omega),
      infEvalInt_eq_add (b 2 : ℤ) fun i hi ↦ hb_ge (i + 2) (by omega),
      show (fun i ↦ b (i + 1 + 1)) = fun i ↦ b (i + 2) from rfl]
    push_cast; rw [zero_add]
  have hy : Int.fract β = (1 + ((b 2 : ℝ) + t)⁻¹)⁻¹ := by
    rw [fract_eq_infEvalInt_cfDigit hβ, infEvalInt_eq_add_inv 0 hb_ge,
      infEvalInt_eq_add (b 1 : ℤ) fun i hi ↦ hb_ge (i + 1) (by omega), hy_tail, hb1']
    push_cast; rw [zero_add]
  rw [hx, hy]
  have hd1 : (b 2 : ℝ) + t ≠ 0 := by positivity
  have hd2 : (b 2 : ℝ) + 1 + t ≠ 0 := by positivity
  have hd3 : 1 + ((b 2 : ℝ) + t)⁻¹ ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3]; ring

private lemma add_intCast_of_inf_shift {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {U : Set (ℕ × ℕ)} (hU : U.Infinite)
    (hmem : ∀ nm ∈ U, convDen α nm.1 = convDen β nm.2 ∧
      convDen α (nm.1 + 1) = convDen β (nm.2 + 1) ∧ nm.2 = nm.1 + 1) :
    α + β = ((⌊α⌋ + ⌊β⌋ + 1 : ℤ) : ℝ) := by
  have hinj : Set.InjOn Prod.fst U := by
    rintro ⟨n, m₁⟩ h1 ⟨n', m₂⟩ h2 (rfl : n = n')
    have h1' := hmem (n, m₁) h1; have h2' := hmem (n, m₂) h2
    exact Prod.ext rfl (by omega)
  obtain ⟨⟨n₀, m₀⟩, hnm₀⟩ := hU.nonempty
  obtain ⟨h0₀, h1₀, hm₀⟩ := hmem (n₀, m₀) hnm₀
  have hbase : cfPartQuotNat β 1 = 1 ∧ cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1 := by
    rcases convDen_pair_eq_imp hα hβ h0₀ h1₀ with ⟨hbad, _⟩ | ⟨_, hb1, ha1, _⟩ | ⟨hbad, _⟩
    · omega
    · exact ⟨hb1, ha1⟩
    · omega
  have hsh : ∀ k, 2 ≤ k → cfPartQuotNat α k = cfPartQuotNat β (k + 1) := fun k hk ↦ by
    obtain ⟨⟨n, m⟩, hnm, hkn⟩ := exists_fst_ge_of_infinite hU hinj k
    obtain ⟨h0, h1, hmeq⟩ := hmem (n, m) hnm
    rcases convDen_pair_eq_imp hα hβ h0 h1 with ⟨hbad, _⟩ | ⟨_, _, _, hagree⟩ | ⟨hbad, _⟩ <;>
      first | omega | exact hagree k hk (by omega)
  have hfr := fract_add_fract_eq_one hα hβ hbase.1 hbase.2 hsh
  have ha := Int.floor_add_fract α; have hb := Int.floor_add_fract β
  push_cast; linarith

/-- Finiteness of consecutive shared convergent denominators: when `α ± β ∉ ℤ`, only finitely
many `(n, m)` satisfy `(q_n(α), q_{n+1}(α)) = (q_m(β), q_{m+1}(β))`. -/
theorem lemma_conseq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsub : ∀ k : ℤ, α - β ≠ k) (hadd : ∀ k : ℤ, α + β ≠ k) :
    {nm : ℕ × ℕ | convDen α nm.1 = convDen β nm.2 ∧
      convDen α (nm.1 + 1) = convDen β (nm.2 + 1)}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  let S : Set (ℕ × ℕ) := {nm : ℕ × ℕ | convDen α nm.1 = convDen β nm.2 ∧
    convDen α (nm.1 + 1) = convDen β (nm.2 + 1)}
  have hinj1 : Set.InjOn Prod.fst S := by
    rintro ⟨n, m₁⟩ h1 ⟨n', m₂⟩ h2 (rfl : n = n')
    have hm : convDen β (m₁ + 1) = convDen β (m₂ + 1) := h1.2.symm.trans h2.2
    exact Prod.ext rfl (by have := convDen_inj_of_pos hβ (by omega) (by omega) hm; omega)
  have hS_split : S = {nm ∈ S | nm.2 = nm.1} ∪ {nm ∈ S | nm.2 = nm.1 + 1} ∪
      {nm ∈ S | nm.1 = nm.2 + 1} := by
    ext ⟨n, m⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases convDen_pair_eq_imp hα hβ h.1 h.2 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inl (Or.inl ⟨h, he.symm⟩)
      · exact Or.inl (Or.inr ⟨h, he⟩)
      · exact Or.inr ⟨h, he⟩
    · rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  rw [show {nm : ℕ × ℕ | convDen α nm.1 = convDen β nm.2 ∧
      convDen α (nm.1 + 1) = convDen β (nm.2 + 1)} = S from rfl, hS_split,
    Set.infinite_union, Set.infinite_union] at hinf
  rcases hinf with (h1 | h2) | h3
  · have hpk : ∀ k, 1 ≤ k → cfPartQuotNat α k = cfPartQuotNat β k := fun k hk ↦ by
      obtain ⟨⟨n, m⟩, ⟨hnm, hmeq⟩, hkn⟩ :=
        exists_fst_ge_of_infinite h1 (hinj1.mono fun _ hx ↦ hx.1) k
      rcases convDen_pair_eq_imp hα hβ hnm.1 hnm.2 with
        ⟨_, hagree⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> first | omega | exact hagree k hk (by omega)
    have hfr := fract_eq_of_partQuot_eq hα hβ hpk
    have ha := Int.floor_add_fract α; have hb := Int.floor_add_fract β
    exact hsub (⌊α⌋ - ⌊β⌋) (by push_cast; linarith)
  · exact hadd (⌊α⌋ + ⌊β⌋ + 1) (add_intCast_of_inf_shift hα hβ h2 fun _ ⟨h, he⟩ ↦ ⟨h.1, h.2, he⟩)
  · have hsum := add_intCast_of_inf_shift hβ hα (h3.image Prod.swap_injective.injOn)
      fun ⟨m, n⟩ ⟨⟨n', m'⟩, ⟨h, he⟩, hsw⟩ ↦ by
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw; rcases hsw with ⟨rfl, rfl⟩
        exact ⟨h.1.symm, h.2.symm, he⟩
    rw [add_comm β α, add_comm ⌊β⌋ ⌊α⌋] at hsum; exact hadd (⌊α⌋ + ⌊β⌋ + 1) hsum

/-- Finiteness of skip-one shared convergent denominators: only finitely many
`(n, m)` satisfy `q_n(α) = q_{m+1}(β)`, `q_{n+2}(α) = q_{m+2}(β)`, and `a_{n+2} = 1`. -/
theorem lemma_conseq_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) :
    {nm : ℕ × ℕ | convDen α nm.1 = convDen β (nm.2 + 1) ∧
      convDen α (nm.1 + 2) = convDen β (nm.2 + 2) ∧
      cfPartQuotNat α (nm.1 + 2) = 1}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  let S : Set (ℕ × ℕ) := {nm : ℕ × ℕ | convDen α nm.1 = convDen β (nm.2 + 1) ∧
    convDen α (nm.1 + 2) = convDen β (nm.2 + 2) ∧ cfPartQuotNat α (nm.1 + 2) = 1}
  have hinj1 : Set.InjOn Prod.fst S := by
    rintro ⟨n, m₁⟩ h1 ⟨n', m₂⟩ h2 (rfl : n = n')
    have hm : convDen β (m₁ + 1) = convDen β (m₂ + 1) := h1.1.symm.trans h2.1
    exact Prod.ext rfl (by have := convDen_inj_of_pos hβ (by omega) (by omega) hm; omega)
  have hinj2 : Set.InjOn Prod.snd S := by
    rintro ⟨n₁, m⟩ h1 ⟨n₂, m'⟩ h2 (rfl : m = m')
    have hn : convDen α (n₁ + 2) = convDen α (n₂ + 2) := h1.2.1.trans h2.2.1.symm
    exact Prod.ext (by have := convDen_inj_of_pos hα (by omega) (by omega) hn; omega) rfl
  let T : Set (ℕ × ℕ) := {nm ∈ S | 4 ≤ nm.1 ∧ 4 ≤ nm.2}
  have hT_inf : T.Infinite := by
    refine (hinf.sdiff ((finite_subset_proj_lt hinj1 4).union (finite_subset_proj_lt hinj2 4))).mono
      fun ⟨n, m⟩ ⟨hnm, hnot⟩ ↦ ⟨hnm, ?_, ?_⟩ <;>
      by_contra hlt <;> apply hnot <;> simp only [Set.mem_union, Set.mem_ofPred_eq]
    · exact Or.inl ⟨hnm, by omega⟩
    · exact Or.inr ⟨hnm, by omega⟩
  have hT_split : T = {nm ∈ T | nm.1 = nm.2 + 1} ∪ {nm ∈ T | nm.1 = nm.2} ∪
      {nm ∈ T | nm.1 = nm.2 + 2} := by
    ext ⟨n, m⟩; refine ⟨fun ⟨hnm, hn4, hm4⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, hcases⟩ := convDen_skip_eq_imp hα hβ (by omega) (by omega) hnm.1 hnm.2.1 hnm.2.2
      rcases hcases with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inl (Or.inl ⟨⟨hnm, hn4, hm4⟩, he⟩)
      · exact Or.inl (Or.inr ⟨⟨hnm, hn4, hm4⟩, he⟩)
      · exact Or.inr ⟨⟨hnm, hn4, hm4⟩, he⟩
    · rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  rw [hT_split, Set.infinite_union, Set.infinite_union] at hT_inf
  have hstep : ∀ {U : Set (ℕ × ℕ)}, U.Infinite → U ⊆ T →
      ∃ n₁ m₁ n₂ m₂, (n₁, m₁) ∈ U ∧ (n₂, m₂) ∈ U ∧ n₁ + 3 ≤ n₂ ∧ 4 ≤ n₁ ∧ 4 ≤ m₁ ∧
        4 ≤ n₂ ∧ 4 ≤ m₂ ∧ cfPartQuotNat α (n₁ + 1) + 1 = cfPartQuotNat β (m₁ + 2) ∧
        ((n₂ = m₂ + 1 ∧ ∀ k, 1 ≤ k → k ≤ n₂ → cfPartQuotNat α k = cfPartQuotNat β k) ∨
         (n₂ = m₂ ∧ cfPartQuotNat β 1 = 1 ∧ cfPartQuotNat α 1 = cfPartQuotNat β 2 + 1 ∧
            ∀ k, 2 ≤ k → k ≤ n₂ → cfPartQuotNat α k = cfPartQuotNat β (k + 1)) ∨
         (n₂ = m₂ + 2 ∧ cfPartQuotNat α 1 = 1 ∧ cfPartQuotNat β 1 = cfPartQuotNat α 2 + 1 ∧
            ∀ k, 2 ≤ k → k ≤ m₂ + 1 → cfPartQuotNat β k = cfPartQuotNat α (k + 1))) := by
    intro U hU hUT
    obtain ⟨⟨n₁, m₁⟩, hp₁⟩ := hU.nonempty
    obtain ⟨⟨n₂, m₂⟩, hp₂, hbig⟩ :=
      exists_fst_ge_of_infinite hU (hinj1.mono fun _ hx ↦ (hUT hx).1) (n₁ + 3)
    obtain ⟨h1, hn₁, hm₁⟩ := hUT hp₁; obtain ⟨h2, hn₂, hm₂⟩ := hUT hp₂
    obtain ⟨hs, _⟩ := convDen_skip_eq_imp hα hβ (n := n₁) (m := m₁)
      (by omega) (by omega) h1.1 h1.2.1 h1.2.2
    obtain ⟨_, h2c⟩ := convDen_skip_eq_imp hα hβ (n := n₂) (m := m₂)
      (by omega) (by omega) h2.1 h2.2.1 h2.2.2
    exact ⟨n₁, m₁, n₂, m₂, hp₁, hp₂, hbig, hn₁, hm₁, hn₂, hm₂, hs, h2c⟩
  rcases hT_inf with (h1 | h2) | h3
  · obtain ⟨n₁, m₁, n₂, m₂, ⟨_, hd₁⟩, ⟨_, hd₂⟩, hbig, hn₁, _, _, _, hs, h2c⟩ :=
      hstep h1 fun _ hx ↦ hx.1
    dsimp only at hd₁ hd₂; rw [show m₁ + 2 = n₁ + 1 by omega] at hs
    rcases h2c with ⟨_, hagree⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;>
      first | omega | (have heq := hagree (n₁ + 1) (by omega) (by omega); omega)
  · obtain ⟨n₁, m₁, n₂, m₂, ⟨_, hd₁⟩, ⟨_, hd₂⟩, hbig, hn₁, _, _, _, hs, h2c⟩ :=
      hstep h2 fun _ hx ↦ hx.1
    dsimp only at hd₁ hd₂; rw [show m₁ + 2 = n₁ + 1 + 1 by omega] at hs
    rcases h2c with ⟨hbad, _⟩ | ⟨_, _, _, hagree⟩ | ⟨hbad, _⟩ <;>
      first | omega | (have heq := hagree (n₁ + 1) (by omega) (by omega); omega)
  · obtain ⟨n₁, m₁, n₂, m₂, ⟨_, hd₁⟩, ⟨_, hd₂⟩, hbig, _, hm₁, _, _, hs, h2c⟩ :=
      hstep h3 fun _ hx ↦ hx.1
    dsimp only at hd₁ hd₂
    rcases h2c with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, _, hagree⟩ <;>
      first | omega | (have heq := hagree (m₁ + 2) (by omega) (by omega)
                       rw [show m₁ + 2 + 1 = n₁ + 1 by omega] at heq; omega)

end FinitenessLemmas

/-! ### Interval-Splitting Reciprocal Bound (`lemma_xd`) -/

section LemmaXd

private lemma inv_sub_inv_ge_of_ratio {r small big : ℝ} (hr : 0 < r) (hs : 0 < small)
    (h : r ≤ big / small) : small⁻¹ * (1 - 1 / r) ≤ small⁻¹ - big⁻¹ := by
  have hinv : big⁻¹ ≤ small⁻¹ * (1 / r) := by
    rw [one_div, ← mul_inv, mul_comm small r]
    exact inv_anti₀ (mul_pos hr hs) ((le_div_iff₀ hs).mp h)
  linarith

/-- Interval-splitting reciprocal lower bound: if
`cfXi β s ∈ Set.Ioo (cfXi α n) (cfXi α (n - 1))` with `1 ≤ n`, then either
`(cfXi β s)⁻¹ - (cfXi α (n - 1))⁻¹` or `(cfXi α n)⁻¹ - (cfXi β s)⁻¹` is bounded below
by the corresponding convergent factor times `1 - 1 / √(cfIter α (n + 1))`. -/
theorem lemma_xd {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {n s : ℕ} (hn : 1 ≤ n)
    (hmem : cfXi β s ∈ Set.Ioo (cfXi α n) (cfXi α (n - 1))) :
    (cfXi β s)⁻¹ - (cfXi α (n - 1))⁻¹ ≥
        (convDen β s : ℝ) * (cfIter β (s + 1) + (convDenPred β s : ℝ) / convDen β s) *
          (1 - 1 / √(cfIter α (n + 1))) ∨
      (cfXi α n)⁻¹ - (cfXi β s)⁻¹ ≥
        (convDen α n : ℝ) * (cfIter α (n + 1) + (convDenPred α n : ℝ) / convDen α n) *
          (1 - 1 / √(cfIter α (n + 1))) := by
  rcases eq_or_lt_of_le (convDen_mono hα (Nat.sub_le n 1)) with heq | hlt
  · have hxi : cfXi α n = cfXi α (n - 1) := by rw [cfXi_def, cfXi_def, heq]
    rw [hxi] at hmem; linarith [hmem.1, hmem.2]
  · have hrat := cfXi_ratio hα hn hlt
    have hα_gt1 := one_lt_cfIter_succ hα n
    have hα_pos : 0 < cfIter α (n + 1) := by linarith
    have hs_pos := Real.sqrt_pos.mpr hα_pos
    have hfac_nonneg : 0 ≤ 1 - 1 / √(cfIter α (n + 1)) := by
      have hs1 : 1 < √(cfIter α (n + 1)) := by rw [Real.lt_sqrt (by norm_num)]; linarith
      rw [sub_nonneg, one_div]; exact (inv_lt_one_of_one_lt₀ hs1).le
    have hx_n := cfXi_pos hα n; have hx_p := cfXi_pos hα (n - 1); have hy_s := cfXi_pos hβ s
    have hprod : (cfXi α (n - 1) / cfXi β s) * (cfXi β s / cfXi α n) =
        √(cfIter α (n + 1)) * √(cfIter α (n + 1)) := by
      rw [Real.mul_self_sqrt hα_pos.le, ← hrat]; field_simp [hx_n.ne', hy_s.ne']
    rcases le_or_gt (√(cfIter α (n + 1))) (cfXi α (n - 1) / cfXi β s) with hcase | hcase
    · left
      have hgap := inv_sub_inv_ge_of_ratio hs_pos hy_s hcase
      have hqs_pos : (convDen β s : ℝ) ≠ 0 := by have := one_le_convDen hβ s; positivity
      have hlow : (convDen β s : ℝ) *
            (cfIter β (s + 1) + (convDenPred β s : ℝ) / convDen β s) ≤ (cfXi β s)⁻¹ := by
        rw [mul_add, mul_div_cancel₀ _ hqs_pos]; exact mul_cfIter_add_pred_le_cfXi_inv hβ s
      exact le_trans (mul_le_mul_of_nonneg_right hlow hfac_nonneg) hgap
    · right
      have hcase2 : √(cfIter α (n + 1)) ≤ cfXi β s / cfXi α n := by
        nlinarith [div_pos hx_p hy_s, div_pos hy_s hx_n]
      have hgap := inv_sub_inv_ge_of_ratio hs_pos hx_n hcase2
      have hqn_pos : (convDen α n : ℝ) ≠ 0 := by have := one_le_convDen hα n; positivity
      rw [show (convDen α n : ℝ) * (cfIter α (n + 1) + (convDenPred α n : ℝ) / convDen α n) =
        (cfXi α n)⁻¹ from by rw [cfXi_inv_eq hα hn, mul_add, mul_div_cancel₀ _ hqn_pos]]
      exact hgap

end LemmaXd

end Papers.arxiv_2104_03405
