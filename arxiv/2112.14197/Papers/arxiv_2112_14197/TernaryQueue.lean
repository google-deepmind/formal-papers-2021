module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Canonical Queue-Trie Characterization for Ternary Twins

Formalization of $S_3$-orbit canonical left-word enumeration (`canonWords`, `evalCanonWords`),
canonical twin ordering (`IsCanonTwinPair`, `hasRTwins_two_iff_canon`), and the queue
dynamic-programming state (`QTrie`, `qtState`, `lookupQTrie`) used in the computer-assisted
ternary count verification for Theorem 1.1 and Table 3
of Dudek–Grytczuk–Ruciński, *Long twins in random words* (`arXiv:2112.14197v3`), under standard
Lean axioms.

## Main declarations

- `canonWords`, `evalCanonWords_eq_sum`: $S_3$-orbit reduction for ternary left halves.
- `IsCanonTwinPair`, `hasRTwins_two_iff_canon`: canonical ordering `e₀ j < e₁ j` for `2`-twins.
- `QTrie`, `initQTrie`, `stepQTrieN`, `qtState`, `lookupQTrie`: queue trie DP over `Fin 3`.
- `CanonPrefix`, `prefixQueue`, `lookupQTrie_qtState_ge_iff`, `lookupQTrie_qtState_bounds`:
  exact bijection between `qtState u` entries and canonical partial twins in `u`, with the
  length bound `2 * m + q.length ≤ u.length`.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset

/-! ### 1. Evaluable Helpers and $S_3$-Canonical Left Words -/

section CanonWords

/-- Strictly ordered `Fin 3` lists modulo `S_3`, keeping constant orbits (weight `3`) and
first-change canonical representatives (weight `6`). -/
@[expose] def canonWordsAux :
    ℕ → List (Fin 3) → Bool → List (List (Fin 3) × ℕ) → List (List (Fin 3) × ℕ)
  | 0, revP, isConst, acc => (revP.reverse, if isConst then 3 else 6) :: acc
  | n + 1, revP, true, acc =>
    canonWordsAux n (0 :: revP) true (canonWordsAux n (1 :: revP) false acc)
  | n + 1, revP, false, acc =>
    canonWordsAux n (0 :: revP) false
      (canonWordsAux n (1 :: revP) false (canonWordsAux n (2 :: revP) false acc))

/-- Canonical `S_3`-orbit representatives of length-`L` ternary words with multiplicities. -/
@[expose] def canonWords : ℕ → List (List (Fin 3) × ℕ)
  | 0 => [([], 1)]
  | n + 1 => canonWordsAux n [0] true []

/-- Force eager WHNF reduction of a `Nat` argument inside kernel computation. -/
@[expose] def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp]
lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Total evaluation of a list of `(word, weight)` pairs against a word functional `f`. -/
def evalWeightedWords (f : List (Fin 3) → ℕ) (ps : List (List (Fin 3) × ℕ)) : ℕ :=
  (ps.map fun p ↦ p.2 * f p.1).sum

lemma evalWeightedWords_eq (f : List (Fin 3) → ℕ) (ps : List (List (Fin 3) × ℕ)) :
    evalWeightedWords f ps = (ps.map fun p ↦ p.2 * f p.1).sum := by
  rfl

@[simp]
lemma evalWeightedWords_nil (f : List (Fin 3) → ℕ) : evalWeightedWords f [] = 0 := by rfl

@[simp]
lemma evalWeightedWords_cons (f : List (Fin 3) → ℕ) (p : List (Fin 3) × ℕ)
    (ps : List (List (Fin 3) × ℕ)) :
    evalWeightedWords f (p :: ps) = p.2 * f p.1 + evalWeightedWords f ps := by rfl

private lemma canonWordsAux_length :
    ∀ (n : ℕ) (revP : List (Fin 3)) (isConst : Bool) (acc : List (List (Fin 3) × ℕ)),
      (∀ p ∈ acc, p.1.length = revP.length + n) →
      ∀ p ∈ canonWordsAux n revP isConst acc, p.1.length = revP.length + n
  | 0, revP, isConst, acc, hacc, p, hp => by
    simp only [canonWordsAux, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact hacc p hp
  | n + 1, revP, true, acc, hacc, p, hp => by
    simp only [canonWordsAux] at hp
    have h1 := canonWordsAux_length n (1 :: revP) false acc
      (fun q hq ↦ by simpa [Nat.add_assoc, Nat.add_comm] using hacc q hq)
    have h2 := canonWordsAux_length n (0 :: revP) true _ h1 p hp
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h2
  | n + 1, revP, false, acc, hacc, p, hp => by
    simp only [canonWordsAux] at hp
    have h2 := canonWordsAux_length n (2 :: revP) false acc
      (fun q hq ↦ by simpa [Nat.add_assoc, Nat.add_comm] using hacc q hq)
    have h1 := canonWordsAux_length n (1 :: revP) false _ h2
    have h0 := canonWordsAux_length n (0 :: revP) false _ h1 p hp
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h0

/-- Every word produced by `canonWords L` has length `L`. -/
lemma canonWords_length {L : ℕ} {p : List (Fin 3) × ℕ} (hp : p ∈ canonWords L) :
    p.1.length = L := by
  cases L with
  | zero =>
    simp only [canonWords, List.mem_singleton] at hp
    subst hp; rfl
  | succ n =>
    simpa [Nat.add_comm] using
      canonWordsAux_length n [0] true [] (fun _ h ↦ nomatch h) p hp

private lemma sum_fin_succ {n : ℕ} (g : (Fin (n + 1) → Fin 3) → ℕ) :
    (∑ w : Fin (n + 1) → Fin 3, g w) =
      ∑ c : Fin 3, ∑ w : Fin n → Fin 3, g (Fin.cons c w) := by
  have heq : (∑ w : Fin (n + 1) → Fin 3, g w) =
      ∑ p : Fin 3 × (Fin n → Fin 3), g (Fin.cons p.1 p.2) := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 3)).symm g
      (fun p ↦ g (Fin.cons p.1 p.2)) fun w ↦ ?_
    simp
  rw [heq, Fintype.sum_prod_type]

private lemma canonWordsAux_false_eval (f : List (Fin 3) → ℕ) :
    ∀ (n : ℕ) (revP : List (Fin 3)) (acc : List (List (Fin 3) × ℕ)),
      evalWeightedWords f (canonWordsAux n revP false acc) =
        6 * (∑ w : Fin n → Fin 3, f (revP.reverse ++ List.ofFn w)) +
          evalWeightedWords f acc
  | 0, revP, acc => by
    simp [canonWordsAux, List.ofFn_zero]
  | n + 1, revP, acc => by
    simp only [canonWordsAux]
    rw [canonWordsAux_false_eval f n (0 :: revP),
      canonWordsAux_false_eval f n (1 :: revP),
      canonWordsAux_false_eval f n (2 :: revP),
      sum_fin_succ (fun w ↦ f (revP.reverse ++ List.ofFn w)),
      Fin.sum_univ_three]
    have hrep (c : Fin 3) :
        ∑ w : Fin n → Fin 3, f ((c :: revP).reverse ++ List.ofFn w) =
          ∑ w : Fin n → Fin 3, f (revP.reverse ++ List.ofFn (Fin.cons c w)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [List.ofFn_succ, List.append_assoc]
    rw [hrep 0, hrep 1, hrep 2]
    ring

private noncomputable def permOfDistinct {a b : Fin 3} (_hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  Equiv.swap b (Equiv.swap 0 a 1) * Equiv.swap 0 a

private lemma permOfDistinct_zero {a b : Fin 3} (hab : a ≠ b) : permOfDistinct hab 0 = a := by
  have h0a : Equiv.swap (0 : Fin 3) a 0 = a := Equiv.swap_apply_left 0 a
  have h1 : Equiv.swap (0 : Fin 3) a 1 ≠ a := by
    intro h
    have : (1 : Fin 3) = 0 := (Equiv.swap (0 : Fin 3) a).injective (h.trans h0a.symm)
    exact absurd this (by decide)
  change (Equiv.swap b (Equiv.swap (0 : Fin 3) a 1)) (Equiv.swap (0 : Fin 3) a 0) = a
  rw [h0a]
  exact Equiv.swap_apply_of_ne_of_ne hab h1.symm

private lemma permOfDistinct_one {a b : Fin 3} (hab : a ≠ b) : permOfDistinct hab 1 = b := by
  change (Equiv.swap b (Equiv.swap (0 : Fin 3) a 1)) (Equiv.swap (0 : Fin 3) a 1) = b
  rw [Equiv.swap_apply_right]

private lemma canonWordsAux_true_eval (f : List (Fin 3) → ℕ)
    (hf : ∀ (σ : Equiv.Perm (Fin 3)) (xs : List (Fin 3)), f (xs.map σ) = f xs) :
    ∀ (n k : ℕ) (acc : List (List (Fin 3) × ℕ)),
      evalWeightedWords f (canonWordsAux n (List.replicate (k + 1) 0) true acc) =
        (∑ c : Fin 3, ∑ w : Fin n → Fin 3,
          f (List.replicate (k + 1) c ++ List.ofFn w)) +
          evalWeightedWords f acc
  | 0, k, acc => by
    simp only [canonWordsAux, evalWeightedWords_cons, ↓reduceIte, List.reverse_replicate,
      List.ofFn_zero, List.append_nil, Fintype.sum_unique, Fin.sum_univ_three]
    have hc (c : Fin 3) : f (List.replicate (k + 1) c) = f (List.replicate (k + 1) 0) := by
      have h := hf (Equiv.swap 0 c) (List.replicate (k + 1) 0)
      simpa [List.map_replicate, Equiv.swap_apply_left] using h
    rw [hc 0, hc 1, hc 2]
    ring
  | n + 1, k, acc => by
    simp only [canonWordsAux]
    have h0rep : (0 : Fin 3) :: List.replicate (k + 1) 0 = List.replicate (k + 2) 0 := rfl
    have h1 : ((1 : Fin 3) :: List.replicate (k + 1) 0).reverse =
        List.replicate (k + 1) 0 ++ [1] := by
      simp
    rw [h0rep, canonWordsAux_true_eval f hf n (k + 1),
      canonWordsAux_false_eval f n (1 :: List.replicate (k + 1) 0) acc, h1]
    have hsplit (c : Fin 3) :
        ∑ w : Fin (n + 1) → Fin 3, f (List.replicate (k + 1) c ++ List.ofFn w) =
          (∑ w : Fin n → Fin 3, f (List.replicate (k + 2) c ++ List.ofFn w)) +
          ∑ d ∈ (Finset.univ : Finset (Fin 3)).erase c,
            ∑ w : Fin n → Fin 3, f (List.replicate (k + 1) c ++ [d] ++ List.ofFn w) := by
      rw [sum_fin_succ]
      have hc_mem : c ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ c
      rw [← Finset.add_sum_erase Finset.univ _ hc_mem]
      congr 1
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hrep2 : List.replicate (k + 2) c = List.replicate (k + 1) c ++ [c] :=
          List.replicate_succ'
        rw [List.ofFn_succ, hrep2, List.append_assoc]
        rfl
      · refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [List.ofFn_succ, List.append_assoc]
        rfl
    have hperm (c d : Fin 3) (hcd : d ∈ (Finset.univ : Finset (Fin 3)).erase c) :
        ∑ w : Fin n → Fin 3, f (List.replicate (k + 1) c ++ [d] ++ List.ofFn w) =
          ∑ w : Fin n → Fin 3, f (List.replicate (k + 1) 0 ++ [1] ++ List.ofFn w) := by
      have hne : c ≠ d := (Finset.mem_erase.mp hcd).1.symm
      let σ := permOfDistinct hne
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun w ↦ ?_).symm
      have heq : (List.replicate (k + 1) 0 ++ [1] ++ List.ofFn w).map σ =
          List.replicate (k + 1) c ++ [d] ++ List.ofFn (σ ∘ w) := by
        simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
          List.map_ofFn]
        dsimp only [σ]
        rw [permOfDistinct_zero hne, permOfDistinct_one hne]
      rw [← hf σ, heq]
      rfl
    have hsum_er (c : Fin 3) :
        ∑ d ∈ (Finset.univ : Finset (Fin 3)).erase c,
          ∑ w : Fin n → Fin 3, f (List.replicate (k + 1) c ++ [d] ++ List.ofFn w) =
          2 * ∑ w : Fin n → Fin 3, f (List.replicate (k + 1) 0 ++ [1] ++ List.ofFn w) := by
      rw [Finset.sum_congr rfl (fun d hd ↦ hperm c d hd), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    simp_rw [hsplit, hsum_er]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- Sum of `wt * f w` over `(w, wt) ∈ canonWords L` equals `∑ w : Fin L → Fin 3, f (List.ofFn w)`
for every `S_3`-invariant functional `f`. -/
theorem evalCanonWords_eq_sum {L : ℕ} (f : List (Fin 3) → ℕ)
    (hf : ∀ (σ : Equiv.Perm (Fin 3)) (xs : List (Fin 3)), f (xs.map σ) = f xs) :
    evalWeightedWords f (canonWords L) = ∑ w : Fin L → Fin 3, f (List.ofFn w) := by
  cases L with
  | zero =>
    simp [canonWords, evalWeightedWords, List.ofFn_zero]
  | succ n =>
    have h := canonWordsAux_true_eval f hf n 0 []
    simp only [evalWeightedWords_nil, add_zero] at h
    have h1 : ([0] : List (Fin 3)) = List.replicate (0 + 1) 0 := rfl
    rw [canonWords, h1, h, sum_fin_succ]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp [List.ofFn_succ]

/-- The weights in `canonWords L` sum to `3 ^ L`. -/
theorem canonWords_sum_weights (L : ℕ) :
    ((canonWords L).map Prod.snd).sum = 3 ^ L := by
  have h := evalCanonWords_eq_sum (L := L) (fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [evalWeightedWords, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul] at h
  exact h

end CanonWords

/-! ### 2. Canonical Orientation for `2`-Twins -/

section CanonTwinPair

/-- A canonical `2`-twin pair of length `t`: disjoint order embeddings `e₀, e₁ : Fin t ↪o Fin n`
satisfying `e₀ j < e₁ j` at every index `j : Fin t`. -/
structure IsCanonTwinPair {n : ℕ} (t : ℕ) (e₀ e₁ : Fin t ↪o Fin n) : Prop where
  disjoint : Disjoint (Set.range e₀) (Set.range e₁)
  lt_pair : ∀ j : Fin t, e₀ j < e₁ j

/-- Every `2`-twin family can be canonicalized by taking pointwise `min` and `max`. -/
theorem hasRTwins_two_iff_canon {α : Type*} {n t : ℕ} (w : Fin n → α) :
    HasRTwins 2 t w ↔
      ∃ e₀ e₁ : Fin t ↪o Fin n, IsCanonTwinPair t e₀ e₁ ∧ ∀ j : Fin t, w (e₀ j) = w (e₁ j) := by
  constructor
  · intro htw
    rw [hasRTwins_def] at htw
    obtain ⟨F⟩ := htw
    let p₀ : Fin t → Fin n := fun j ↦ min (F.emb 0 j) (F.emb 1 j)
    let p₁ : Fin t → Fin n := fun j ↦ max (F.emb 0 j) (F.emb 1 j)
    have hmono₀ : StrictMono p₀ := fun i j hij ↦ by
      have h0 : F.emb 0 i < F.emb 0 j := (F.emb 0).strictMono hij
      have h1 : F.emb 1 i < F.emb 1 j := (F.emb 1).strictMono hij
      exact lt_min (lt_of_le_of_lt (min_le_left _ _) h0) (lt_of_le_of_lt (min_le_right _ _) h1)
    have hmono₁ : StrictMono p₁ := fun i j hij ↦ by
      have h0 : F.emb 0 i < F.emb 0 j := (F.emb 0).strictMono hij
      have h1 : F.emb 1 i < F.emb 1 j := (F.emb 1).strictMono hij
      exact max_lt (lt_of_lt_of_le h0 (le_max_left _ _)) (lt_of_lt_of_le h1 (le_max_right _ _))
    let e₀ := OrderEmbedding.ofStrictMono p₀ hmono₀
    let e₁ := OrderEmbedding.ofStrictMono p₁ hmono₁
    have hne : ∀ a b : Fin t, F.emb 0 a ≠ F.emb 1 b :=
      fun a b ↦ F.emb_ne (by decide : (0 : Fin 2) ≠ 1) a b
    refine ⟨e₀, e₁, ⟨?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      simp only [e₀, e₁, OrderEmbedding.coe_ofStrictMono, p₀, p₁] at hj
      rcases min_cases (F.emb 0 i) (F.emb 1 i) with ⟨hm₀, hle₀⟩ | ⟨hm₀, hlt₀⟩ <;>
        rcases max_cases (F.emb 0 j) (F.emb 1 j) with ⟨hm₁, hle₁⟩ | ⟨hm₁, hlt₁⟩ <;>
        rw [hm₀, hm₁] at hj
      · obtain rfl : j = i := (F.emb 0).injective hj
        exact hne j j (le_antisymm hle₀ hle₁)
      · exact hne i j hj.symm
      · exact hne j i hj
      · obtain rfl : j = i := (F.emb 1).injective hj
        exact hne j j (le_antisymm hlt₁.le hlt₀.le)
    · intro j
      simp only [e₀, e₁, OrderEmbedding.coe_ofStrictMono, p₀, p₁]
      exact lt_of_le_of_ne min_le_max fun h ↦ by
        rcases min_cases (F.emb 0 j) (F.emb 1 j) with ⟨hm₀, hle₀⟩ | ⟨hm₀, hlt₀⟩ <;>
          rcases max_cases (F.emb 0 j) (F.emb 1 j) with ⟨hm₁, hle₁⟩ | ⟨hm₁, hlt₁⟩ <;>
          rw [hm₀, hm₁] at h
        · exact hne j j (le_antisymm hle₀ hle₁)
        · exact hne j j h
        · exact hne j j h.symm
        · exact hne j j (le_antisymm hlt₁.le hlt₀.le)
    · intro j
      simp only [e₀, e₁, OrderEmbedding.coe_ofStrictMono, p₀, p₁]
      rcases le_total (F.emb 0 j) (F.emb 1 j) with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact F.agree 0 1 j
      · rw [min_eq_right h, max_eq_left h]
        exact F.agree 1 0 j
  · rintro ⟨e₀, e₁, hcanon, hagree⟩
    rw [hasRTwins_iff]
    refine ⟨![e₀, e₁], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hcanon.disjoint
      · exact hcanon.disjoint.symm
      · exact absurd rfl hab
    · intro a b j
      fin_cases a <;> fin_cases b
      · rfl
      · exact hagree j
      · exact (hagree j).symm
      · rfl

end CanonTwinPair

/-! ### 3. Queue Trie DP (`QTrie`) -/

section QueueTrie

/-- Evaluable maximum of two natural numbers via `Nat.ble`. -/
@[expose] def maxNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b
  | false => a

@[simp]
lemma maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  dsimp [maxNat]
  cases h : Nat.ble a b
  · have hlt : b < a := Nat.lt_of_not_le fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; contradiction
    exact (max_eq_left hlt.le).symm
  · have hle : a ≤ b := Nat.ble_eq.mp h
    exact (max_eq_right hle).symm

/-- Increment positive `1 + m` counts while preserving `0` (unreachable state). -/
@[expose] def incPos : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

@[simp] lemma incPos_zero : incPos 0 = 0 := rfl
@[simp] lemma incPos_succ (k : ℕ) : incPos (k + 1) = k + 2 := rfl

lemma incPos_mono {a b : ℕ} (h : a ≤ b) : incPos a ≤ incPos b := by
  cases a <;> cases b <;> simp [incPos] at h ⊢; omega

lemma incPos_max (a b : ℕ) : incPos (max a b) = max (incPos a) (incPos b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (incPos_mono h)]
  · rw [max_eq_left h, max_eq_left (incPos_mono h)]

/-- Ternary queue-state trie storing `1 + max_pairs(q)` (or `0` if unreachable) at key `q`. -/
inductive QTrie where
  | empty
  | node (v : ℕ) (c0 c1 c2 : QTrie)

/-- Initial `QTrie` with `1 + 0 = 1` at the empty queue key. -/
@[expose] def initQTrie : QTrie :=
  QTrie.node 1 QTrie.empty QTrie.empty QTrie.empty

/-- Select child subtree `cv ∈ {0, 1, 2}` of a `QTrie`. -/
@[expose] def childQTrie (cv : ℕ) : QTrie → QTrie
  | QTrie.empty => QTrie.empty
  | QTrie.node _ c0 c1 c2 =>
    match cv with
    | 0 => c0
    | 1 => c1
    | _ => c2

/-- Increment all reachable values in a `QTrie` by `1`. -/
@[expose] def incQTrie : QTrie → QTrie
  | QTrie.empty => QTrie.empty
  | QTrie.node v c0 c1 c2 =>
    forceNat (incPos v) fun v' =>
      QTrie.node v' (incQTrie c0) (incQTrie c1) (incQTrie c2)

/-- Pointwise maximum of `a` with `incQTrie b`. -/
@[expose] def maxIncQTrie : QTrie → QTrie → QTrie
  | a, QTrie.empty => a
  | QTrie.empty, b => incQTrie b
  | QTrie.node av ac0 ac1 ac2, QTrie.node bv bc0 bc1 bc2 =>
    forceNat (maxNat av (incPos bv)) fun v' =>
      QTrie.node v' (maxIncQTrie ac0 bc0) (maxIncQTrie ac1 bc1) (maxIncQTrie ac2 bc2)

/-- Pointwise maximum of two `QTrie`s. -/
@[expose] def maxQTrie : QTrie → QTrie → QTrie
  | QTrie.empty, b => b
  | a, QTrie.empty => a
  | QTrie.node av ac0 ac1 ac2, QTrie.node bv bc0 bc1 bc2 =>
    forceNat (maxNat av bv) fun v' =>
      QTrie.node v' (maxQTrie ac0 bc0) (maxQTrie ac1 bc1) (maxQTrie ac2 bc2)

/-- Merge root value `v` into a `QTrie` via `maxNat`. -/
@[expose] def mergeRootQTrie (v : ℕ) : QTrie → QTrie
  | QTrie.empty =>
    match v with
    | 0 => QTrie.empty
    | _ => QTrie.node v QTrie.empty QTrie.empty QTrie.empty
  | QTrie.node w c0 c1 c2 =>
    forceNat (maxNat v w) fun v' => QTrie.node v' c0 c1 c2

/-- Append symbol `cv ∈ {0, 1, 2}` to the end of every queue key in a `QTrie`. -/
@[expose] def pushBackQTrie (cv : ℕ) : QTrie → QTrie
  | QTrie.empty => QTrie.empty
  | QTrie.node v c0 c1 c2 =>
    let p0 := pushBackQTrie cv c0
    let p1 := pushBackQTrie cv c1
    let p2 := pushBackQTrie cv c2
    match cv with
    | 0 => QTrie.node 0 (mergeRootQTrie v p0) p1 p2
    | 1 => QTrie.node 0 p0 (mergeRootQTrie v p1) p2
    | _ => QTrie.node 0 p0 p1 (mergeRootQTrie v p2)

/-- Strict evaluation helper forcing a `QTrie` before applying `k`. -/
@[expose] def forceQTrie {α : Type} : QTrie → (QTrie → α) → α
  | QTrie.empty, k => k QTrie.empty
  | QTrie.node v c0 c1 c2, k =>
    forceNat v fun v' =>
    forceQTrie c0 fun c0' =>
    forceQTrie c1 fun c1' =>
    forceQTrie c2 fun c2' =>
      k (QTrie.node v' c0' c1' c2')

/-- One forward `QTrie` transition upon reading symbol `cv ∈ {0, 1, 2}`. -/
@[expose] def stepQTrieN (qt : QTrie) (cv : ℕ) : QTrie :=
  maxQTrie (maxIncQTrie qt (childQTrie cv qt)) (pushBackQTrie cv qt)

/-- One forward `QTrie` transition upon reading `c : Fin 3`. -/
@[expose] def stepQTrie (qt : QTrie) (c : Fin 3) : QTrie :=
  stepQTrieN qt c.val

/-- Fold `stepQTrieN` left-to-right over a list of ternary symbols. -/
@[expose] def evalListQTrie : List (Fin 3) → QTrie → QTrie
  | [], qt => qt
  | c :: cs, qt => evalListQTrie cs (stepQTrieN qt c.val)

/-- Reachable queue-state trie after reading ternary prefix `u`. -/
@[expose] def qtState (u : List (Fin 3)) : QTrie :=
  evalListQTrie u initQTrie

/-- Look up the value stored at queue key `q` in a `QTrie`. -/
@[expose] def lookupQTrie : QTrie → List (Fin 3) → ℕ
  | QTrie.empty, _ => 0
  | QTrie.node v _ _ _, [] => v
  | QTrie.node _ c0 c1 c2, c :: cs =>
    match c.val with
    | 0 => lookupQTrie c0 cs
    | 1 => lookupQTrie c1 cs
    | _ => lookupQTrie c2 cs

lemma forceQTrie_eq {α : Type} (qt : QTrie) (k : QTrie → α) : forceQTrie qt k = k qt := by
  induction qt generalizing k with
  | empty => rfl
  | node v c0 c1 c2 ih0 ih1 ih2 =>
    simp [forceQTrie, forceNat_eq, ih0, ih1, ih2]

lemma evalListQTrie_append (u v : List (Fin 3)) (qt : QTrie) :
    evalListQTrie (u ++ v) qt = evalListQTrie v (evalListQTrie u qt) := by
  induction u generalizing qt with
  | nil => rfl
  | cons a as ih => exact ih (stepQTrieN qt a.val)

lemma qtState_snoc (u : List (Fin 3)) (c : Fin 3) :
    qtState (u ++ [c]) = stepQTrieN (qtState u) c.val := by
  simp [qtState, evalListQTrie_append, evalListQTrie]

@[simp]
lemma lookupQTrie_initQTrie (q : List (Fin 3)) :
    lookupQTrie initQTrie q = if q = [] then 1 else 0 := by
  cases q with
  | nil => rfl
  | cons a as => fin_cases a <;> rfl

lemma lookupQTrie_childQTrie (c : Fin 3) (qt : QTrie) (q : List (Fin 3)) :
    lookupQTrie (childQTrie c.val qt) q = lookupQTrie qt (c :: q) := by
  cases qt <;> fin_cases c <;> simp [childQTrie, lookupQTrie]

lemma lookupQTrie_incQTrie (qt : QTrie) (q : List (Fin 3)) :
    lookupQTrie (incQTrie qt) q = incPos (lookupQTrie qt q) := by
  induction qt generalizing q with
  | empty => simp [incQTrie, lookupQTrie]
  | node v c0 c1 c2 ih0 ih1 ih2 =>
    cases q with
    | nil => simp [incQTrie, lookupQTrie]
    | cons a as =>
      fin_cases a <;> simp [incQTrie, lookupQTrie, ih0, ih1, ih2]

lemma lookupQTrie_maxIncQTrie (a b : QTrie) (q : List (Fin 3)) :
    lookupQTrie (maxIncQTrie a b) q = max (lookupQTrie a q) (incPos (lookupQTrie b q)) := by
  induction a generalizing b q with
  | empty =>
    cases b <;> simp [maxIncQTrie, lookupQTrie, lookupQTrie_incQTrie]
  | node av ac0 ac1 ac2 ih0 ih1 ih2 =>
    cases b with
    | empty => simp [maxIncQTrie, lookupQTrie]
    | node bv bc0 bc1 bc2 =>
      cases q with
      | nil => simp [maxIncQTrie, lookupQTrie]
      | cons a as =>
        fin_cases a <;> simp [maxIncQTrie, lookupQTrie, ih0, ih1, ih2]

lemma lookupQTrie_maxQTrie (a b : QTrie) (q : List (Fin 3)) :
    lookupQTrie (maxQTrie a b) q = max (lookupQTrie a q) (lookupQTrie b q) := by
  induction a generalizing b q with
  | empty => simp [maxQTrie, lookupQTrie]
  | node av ac0 ac1 ac2 ih0 ih1 ih2 =>
    cases b with
    | empty => simp [maxQTrie, lookupQTrie]
    | node bv bc0 bc1 bc2 =>
      cases q with
      | nil => simp [maxQTrie, lookupQTrie]
      | cons a as =>
        fin_cases a <;> simp [maxQTrie, lookupQTrie, ih0, ih1, ih2]

lemma lookupQTrie_mergeRootQTrie (v : ℕ) (qt : QTrie) (q : List (Fin 3)) :
    lookupQTrie (mergeRootQTrie v qt) q =
      if q = [] then max v (lookupQTrie qt []) else lookupQTrie qt q := by
  cases qt with
  | empty =>
    cases v with
    | zero => cases q with | nil => rfl | cons a as => fin_cases a <;> rfl
    | succ k => cases q with | nil => simp [mergeRootQTrie, lookupQTrie] | cons a as =>
      fin_cases a <;> simp [mergeRootQTrie, lookupQTrie]
  | node w c0 c1 c2 =>
    cases q with
    | nil => simp [mergeRootQTrie, lookupQTrie]
    | cons a as => fin_cases a <;> simp [mergeRootQTrie, lookupQTrie]

lemma lookupQTrie_pushBackQTrie (c : Fin 3) (qt : QTrie) (q : List (Fin 3)) :
    lookupQTrie (pushBackQTrie c.val qt) q =
      if q.getLast? = some c then lookupQTrie qt q.dropLast else 0 := by
  induction qt generalizing q with
  | empty => simp [pushBackQTrie, lookupQTrie]
  | node v c0 c1 c2 ih0 ih1 ih2 =>
    cases q with
    | nil =>
      fin_cases c <;> simp [pushBackQTrie, lookupQTrie]
    | cons a as =>
      cases as with
      | nil =>
        fin_cases c <;> fin_cases a <;>
          simp [pushBackQTrie, lookupQTrie, lookupQTrie_mergeRootQTrie, ih0, ih1, ih2]
      | cons b bs =>
        fin_cases c <;> fin_cases a <;>
          simp [pushBackQTrie, lookupQTrie, lookupQTrie_mergeRootQTrie, ih0, ih1, ih2,
            List.getLast?_cons_cons, List.dropLast_cons_cons]

/-- Exact lookup equation for `stepQTrieN qt c.val`. -/
theorem lookupQTrie_stepQTrieN (qt : QTrie) (c : Fin 3) (q : List (Fin 3)) :
    lookupQTrie (stepQTrieN qt c.val) q =
      max (max (lookupQTrie qt q) (incPos (lookupQTrie qt (c :: q))))
        (if q.getLast? = some c then lookupQTrie qt q.dropLast else 0) := by
  simp only [stepQTrieN, lookupQTrie_maxQTrie, lookupQTrie_maxIncQTrie,
    lookupQTrie_childQTrie, lookupQTrie_pushBackQTrie]

end QueueTrie

/-! ### 4. Bijection Between `qtState` and Canonical Partial Twins -/

section QueueInvariant

/-- A canonical partial `2`-twin state inside `u : List (Fin 3)`: strictly increasing disjoint
index lists `A, B : List ℕ` into `0 .. u.length - 1` with `B.length ≤ A.length`,
`A[j] < B[j]` for all `j < B.length`, and matching letters `u[A[j]] = u[B[j]]`. -/
structure CanonPrefix (u : List (Fin 3)) (A B : List ℕ) : Prop where
  pairwiseA : A.Pairwise (· < ·)
  pairwiseB : B.Pairwise (· < ·)
  ltA : ∀ a ∈ A, a < u.length
  ltB : ∀ b ∈ B, b < u.length
  disj : ∀ x, x ∈ A → x ∉ B
  len_le : B.length ≤ A.length
  order_lt : ∀ (j : ℕ) (hj : j < B.length),
    A[j]'(lt_of_lt_of_le hj len_le) < B[j]'hj
  agree : ∀ (j : ℕ) (hj : j < B.length),
    u.getD (A[j]'(lt_of_lt_of_le hj len_le)) 0 = u.getD (B[j]'hj) 0

/-- The unmatched ahead queue `(A.drop B.length)` evaluated on `u`. -/
def prefixQueue (u : List (Fin 3)) (A B : List ℕ) : List (Fin 3) :=
  (A.drop B.length).map fun i ↦ u.getD i 0

lemma prefixQueue_eq (u : List (Fin 3)) (A B : List ℕ) :
    prefixQueue u A B = (A.drop B.length).map fun i ↦ u.getD i 0 := by
  rfl

private lemma pairwise_lt_getLast_split {L : List ℕ} {n : ℕ}
    (hp : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n + 1) :
    (∀ x ∈ L, x < n) ∨ ∃ L' : List ℕ, L = L' ++ [n] ∧ L'.Pairwise (· < ·) ∧ ∀ x ∈ L', x < n := by
  rcases L.eq_nil_or_concat with rfl | ⟨L', z, hL⟩
  · exact Or.inl (fun _ h ↦ nomatch h)
  · rw [List.concat_eq_append] at hL
    subst hL
    have hz : z < n + 1 := hlt z (by simp)
    have hL'_lt_z : ∀ x ∈ L', x < z := by
      rw [List.pairwise_append] at hp
      intro x hx
      exact hp.2.2 x hx z (by simp)
    have hpL' : L'.Pairwise (· < ·) := (List.pairwise_append.mp hp).1
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hz) with hzn | rfl
    · refine Or.inl fun x hx ↦ ?_
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact (hL'_lt_z x hx').trans hzn
      · exact hzn
    · exact Or.inr ⟨L', rfl, hpL', hL'_lt_z⟩

private lemma getD_append_lt {u : List (Fin 3)} {c : Fin 3} {i : ℕ} (hi : i < u.length) :
    (u ++ [c]).getD i 0 = u.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_eq {u : List (Fin 3)} {c : Fin 3} :
    (u ++ [c]).getD u.length 0 = c := by
  simp [List.getD_eq_getElem?_getD]

private lemma canonPrefix_extend_keep {u : List (Fin 3)} {c : Fin 3} {A B : List ℕ}
    (h : CanonPrefix u A B) :
    CanonPrefix (u ++ [c]) A B ∧ prefixQueue (u ++ [c]) A B = prefixQueue u A B := by
  refine ⟨{
    pairwiseA := h.pairwiseA
    pairwiseB := h.pairwiseB
    ltA := fun a ha ↦ by simpa using Nat.lt_succ_of_lt (h.ltA a ha)
    ltB := fun b hb ↦ by simpa using Nat.lt_succ_of_lt (h.ltB b hb)
    disj := h.disj
    len_le := h.len_le
    order_lt := h.order_lt
    agree := fun j hj ↦ by
      rw [getD_append_lt (h.ltA _ (List.getElem_mem _)),
        getD_append_lt (h.ltB _ (List.getElem_mem _))]
      exact h.agree j hj
  }, ?_⟩
  simp only [prefixQueue]
  refine List.map_congr_left fun i hi ↦ ?_
  exact getD_append_lt (h.ltA i (List.mem_of_mem_drop hi))

private lemma canonPrefix_extend_match {u : List (Fin 3)} {c : Fin 3} {A B' : List ℕ}
    {q : List (Fin 3)} (h : CanonPrefix u A B') (hq : prefixQueue u A B' = c :: q) :
    CanonPrefix (u ++ [c]) A (B' ++ [u.length]) ∧
      prefixQueue (u ++ [c]) A (B' ++ [u.length]) = q := by
  have hlt : B'.length < A.length := by
    have hmap := congrArg List.length hq
    simp only [prefixQueue, List.length_map, List.length_drop, List.length_cons] at hmap
    omega
  have hc_head : u.getD (A[B'.length]'hlt) 0 = c := by
    have hdrop : A.drop B'.length = A[B'.length]'hlt :: A.drop (B'.length + 1) :=
      List.drop_eq_getElem_cons hlt
    simp only [prefixQueue, hdrop, List.map_cons, List.cons.injEq] at hq
    exact hq.1
  have hlt_n : A[B'.length]'hlt < u.length := h.ltA _ (List.getElem_mem _)
  refine ⟨{
    pairwiseA := h.pairwiseA
    pairwiseB := by
      rw [List.pairwise_append]
      exact ⟨h.pairwiseB, List.pairwise_singleton _ _, fun b hb _ hmem ↦ by
        simp only [List.mem_singleton] at hmem; subst hmem; exact h.ltB b hb⟩
    ltA := fun a ha ↦ by simpa using Nat.lt_succ_of_lt (h.ltA a ha)
    ltB := fun b hb ↦ by
      simp only [List.mem_append, List.mem_singleton, List.length_append,
        List.length_singleton] at hb ⊢
      rcases hb with hb | rfl
      · exact Nat.lt_succ_of_lt (h.ltB b hb)
      · exact Nat.lt_succ_self _
    disj := fun x hxA hxB ↦ by
      simp only [List.mem_append, List.mem_singleton] at hxB
      rcases hxB with hx' | rfl
      · exact h.disj x hxA hx'
      · exact absurd (h.ltA _ hxA) (Nat.lt_irrefl _)
    len_le := by simpa using hlt
    order_lt := fun j hj ↦ by
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · rw [List.getElem_append_left hj']
        exact h.order_lt j hj'
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hlt_n
    agree := fun j hj ↦ by
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · rw [List.getElem_append_left hj',
          getD_append_lt (h.ltA _ (List.getElem_mem _)),
          getD_append_lt (h.ltB _ (List.getElem_mem _))]
        exact h.agree j hj'
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          getD_append_lt hlt_n, getD_append_eq]
        exact hc_head
  }, ?_⟩
  have hdrop : A.drop B'.length = A[B'.length]'hlt :: A.drop (B'.length + 1) :=
    List.drop_eq_getElem_cons hlt
  simp only [prefixQueue, List.length_append, List.length_singleton] at hq ⊢
  rw [hdrop, List.map_cons, List.cons.injEq] at hq
  rw [← hq.2]
  refine List.map_congr_left fun i hi ↦ ?_
  exact getD_append_lt (h.ltA i (List.mem_of_mem_drop hi))

private lemma canonPrefix_extend_push {u : List (Fin 3)} {c : Fin 3} {A' B : List ℕ}
    (h : CanonPrefix u A' B) :
    CanonPrefix (u ++ [c]) (A' ++ [u.length]) B ∧
      prefixQueue (u ++ [c]) (A' ++ [u.length]) B = prefixQueue u A' B ++ [c] := by
  refine ⟨{
    pairwiseA := by
      rw [List.pairwise_append]
      exact ⟨h.pairwiseA, List.pairwise_singleton _ _, fun a ha _ hmem ↦ by
        simp only [List.mem_singleton] at hmem; subst hmem; exact h.ltA a ha⟩
    pairwiseB := h.pairwiseB
    ltA := fun a ha ↦ by
      simp only [List.mem_append, List.mem_singleton, List.length_append,
        List.length_singleton] at ha ⊢
      rcases ha with ha | rfl
      · exact Nat.lt_succ_of_lt (h.ltA a ha)
      · exact Nat.lt_succ_self _
    ltB := fun b hb ↦ by simpa using Nat.lt_succ_of_lt (h.ltB b hb)
    disj := fun x hxA hxB ↦ by
      simp only [List.mem_append, List.mem_singleton] at hxA
      rcases hxA with hx' | rfl
      · exact h.disj x hx' hxB
      · exact absurd (h.ltB _ hxB) (Nat.lt_irrefl _)
    len_le := h.len_le.trans (by simp)
    order_lt := fun j hj ↦ by
      rw [List.getElem_append_left (lt_of_lt_of_le hj h.len_le)]
      exact h.order_lt j hj
    agree := fun j hj ↦ by
      rw [List.getElem_append_left (lt_of_lt_of_le hj h.len_le),
        getD_append_lt (h.ltA _ (List.getElem_mem _)),
        getD_append_lt (h.ltB _ (List.getElem_mem _))]
      exact h.agree j hj
  }, ?_⟩
  simp only [prefixQueue, List.drop_append_of_le_length h.len_le, List.map_append,
    List.map_singleton, getD_append_eq]
  congr 1
  exact List.map_congr_left fun i hi ↦ getD_append_lt (h.ltA i (List.mem_of_mem_drop hi))

/-- Exact characterization of `lookupQTrie (qtState u) q`: `m + 1 ≤ lookupQTrie (qtState u) q`
iff `u` contains a canonical partial twin `(A, B)` with queue `q` and `m ≤ B.length`. -/
theorem lookupQTrie_qtState_ge_iff :
    ∀ (u q : List (Fin 3)) (m : ℕ),
      m + 1 ≤ lookupQTrie (qtState u) q ↔
        ∃ A B : List ℕ, CanonPrefix u A B ∧ prefixQueue u A B = q ∧ m ≤ B.length := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro q m
    simp only [qtState, evalListQTrie, lookupQTrie_initQTrie]
    constructor
    · intro h
      split_ifs at h with hq
      · subst hq
        have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨[], [], {
          pairwiseA := List.Pairwise.nil
          pairwiseB := List.Pairwise.nil
          ltA := fun _ h ↦ nomatch h
          ltB := fun _ h ↦ nomatch h
          disj := fun _ h ↦ nomatch h
          len_le := le_rfl
          order_lt := fun _ h ↦ nomatch h
          agree := fun _ h ↦ nomatch h
        }, rfl, le_rfl⟩
      · omega
    · rintro ⟨A, B, h, hq, hm⟩
      have hA : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha ↦ nomatch h.ltA a ha
      have hB : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ nomatch h.ltB b hb
      subst hA hB
      simp only [prefixQueue, List.length_nil, List.drop_zero, List.map_nil] at hq hm
      subst hq
      have hm0 : m = 0 := by omega
      subst hm0
      simp
  | append_singleton u c ih =>
    intro q m
    rw [qtState_snoc, lookupQTrie_stepQTrieN]
    constructor
    · intro h
      rw [le_max_iff, le_max_iff] at h
      rcases h with (hkeep | hpop) | hpush
      · obtain ⟨A, B, hc, hq, hm⟩ := (ih q m).mp hkeep
        exact ⟨A, B, (canonPrefix_extend_keep hc).1,
          (canonPrefix_extend_keep hc).2.trans hq, hm⟩
      · have hpos : lookupQTrie (qtState u) (c :: q) ≠ 0 := by
          intro h0; rw [h0] at hpop; simp at hpop
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        rw [hk, incPos_succ] at hpop
        have hk_ge : (m - 1) + 1 ≤ lookupQTrie (qtState u) (c :: q) := by omega
        obtain ⟨A, B', hc, hq, hm⟩ := (ih (c :: q) (m - 1)).mp hk_ge
        obtain ⟨hc', hq'⟩ := canonPrefix_extend_match hc hq
        exact ⟨A, B' ++ [u.length], hc', hq', by simp; omega⟩
      · split_ifs at hpush with hlast
        · rcases q.eq_nil_or_concat with rfl | ⟨q', x, hqx⟩
          · simp at hlast
          · rw [List.concat_eq_append] at hqx
            subst hqx
            simp only [List.getLast?_concat, Option.some.injEq] at hlast
            subst hlast
            simp only [List.dropLast_concat] at hpush
            obtain ⟨A', B, hc, hq, hm⟩ := (ih q' m).mp hpush
            obtain ⟨hc', hq'⟩ := canonPrefix_extend_push hc
            exact ⟨A' ++ [u.length], B, hc', hq'.trans (by simp [hq]), hm⟩
        · omega
    · rintro ⟨A, B, hc, hq, hm⟩
      have hltA : ∀ a ∈ A, a < u.length + 1 := by
        simpa [List.length_append] using hc.ltA
      have hltB : ∀ b ∈ B, b < u.length + 1 := by
        simpa [List.length_append] using hc.ltB
      rcases pairwise_lt_getLast_split hc.pairwiseA hltA with
        hA_lt | ⟨A', rfl, hpA', hA'_lt⟩
      · rcases pairwise_lt_getLast_split hc.pairwiseB hltB with
          hB_lt | ⟨B', rfl, hpB', hB'_lt⟩
        · have hc_u : CanonPrefix u A B := {
            pairwiseA := hc.pairwiseA
            pairwiseB := hc.pairwiseB
            ltA := hA_lt
            ltB := hB_lt
            disj := hc.disj
            len_le := hc.len_le
            order_lt := hc.order_lt
            agree := fun j hj ↦ by
              have h1 := hc.agree j hj
              rwa [getD_append_lt (hA_lt _ (List.getElem_mem _)),
                getD_append_lt (hB_lt _ (List.getElem_mem _))] at h1
          }
          have hqu : prefixQueue u A B = q :=
            ((canonPrefix_extend_keep hc_u).2.symm).trans hq
          have h1 := (ih q m).mpr ⟨A, B, hc_u, hqu, hm⟩
          omega
        · have hBlen : B'.length < A.length := by
            have hle := hc.len_le
            simp only [List.length_append, List.length_singleton] at hle
            exact hle
          have hc_u : CanonPrefix u A B' := {
            pairwiseA := hc.pairwiseA
            pairwiseB := hpB'
            ltA := hA_lt
            ltB := hB'_lt
            disj := fun x hxA hxB ↦ hc.disj x hxA (by simp [hxB])
            len_le := hBlen.le
            order_lt := fun j hj ↦ by
              have h := hc.order_lt j (by simp; omega)
              rwa [List.getElem_append_left hj] at h
            agree := fun j hj ↦ by
              have h := hc.agree j (by simp; omega)
              rw [List.getElem_append_left hj,
                getD_append_lt (hA_lt _ (List.getElem_mem _)),
                getD_append_lt (hB'_lt _ (List.getElem_mem _))] at h
              exact h
          }
          have hagree_last := hc.agree B'.length (by simp)
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
            getD_append_lt (hA_lt _ (List.getElem_mem _)), getD_append_eq] at hagree_last
          have hqu : prefixQueue u A B' = c :: q := by
            have hdrop : A.drop B'.length = A[B'.length]'hBlen :: A.drop (B'.length + 1) :=
              List.drop_eq_getElem_cons hBlen
            simp only [prefixQueue, hdrop, List.map_cons, hagree_last]
            congr 1
            rw [← hq]
            simp only [prefixQueue, List.length_append, List.length_singleton]
            exact List.map_congr_left fun i hi ↦
              (getD_append_lt (hA_lt i (List.mem_of_mem_drop hi))).symm
          have h1 := (ih (c :: q) B'.length).mpr ⟨A, B', hc_u, hqu, le_rfl⟩
          have hinc : B'.length + 2 ≤ incPos (lookupQTrie (qtState u) (c :: q)) := by
            obtain ⟨k, hk⟩ : ∃ k, lookupQTrie (qtState u) (c :: q) = k + 1 :=
              ⟨lookupQTrie (qtState u) (c :: q) - 1, by omega⟩
            rw [hk, incPos_succ]
            omega
          simp only [List.length_append, List.length_singleton] at hm
          omega
      · have hnot_n_B : u.length ∉ B := hc.disj u.length (by simp)
        have hB_lt : ∀ b ∈ B, b < u.length := fun b hb ↦ by
          have hb' := hltB b hb
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb') with h | rfl
          · exact h
          · exact absurd hb hnot_n_B
        have hBlen : B.length ≤ A'.length := by
          by_contra hgt
          have heq : B.length = A'.length + 1 := by
            have hle := hc.len_le
            simp only [List.length_append, List.length_singleton] at hle
            omega
          have hord := hc.order_lt A'.length (by omega)
          simp only [List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero] at hord
          exact absurd (hord.trans (hB_lt _ (List.getElem_mem _))) (Nat.lt_irrefl _)
        have hc_u : CanonPrefix u A' B := {
          pairwiseA := hpA'
          pairwiseB := hc.pairwiseB
          ltA := hA'_lt
          ltB := hB_lt
          disj := fun x hxA hxB ↦ hc.disj x (by simp [hxA]) hxB
          len_le := hBlen
          order_lt := fun j hj ↦ by
            have h := hc.order_lt j hj
            rwa [List.getElem_append_left (lt_of_lt_of_le hj hBlen)] at h
          agree := fun j hj ↦ by
            have h := hc.agree j hj
            rw [List.getElem_append_left (lt_of_lt_of_le hj hBlen),
              getD_append_lt (hA'_lt _ (List.getElem_mem _)),
              getD_append_lt (hB_lt _ (List.getElem_mem _))] at h
            exact h
        }
        have hq_push : q = prefixQueue u A' B ++ [c] := by
          rw [← hq, (canonPrefix_extend_push hc_u).2]
        have hlast : q.getLast? = some c := by simp [hq_push]
        have hdrop : q.dropLast = prefixQueue u A' B := by simp [hq_push]
        have h1 := (ih q.dropLast m).mpr ⟨A', B, hc_u, hdrop.symm, hm⟩
        rw [ite_eq_left hlast]
        omega

private lemma pairwise_lt_nodup {L : List ℕ} (h : L.Pairwise (· < ·)) : L.Nodup :=
  h.imp fun {_ _} hlt ↦ ne_of_lt hlt

/-- Any reachable `(q, m)` in `qtState u` satisfies `2 * m + q.length ≤ u.length`. -/
theorem lookupQTrie_qtState_bounds {u q : List (Fin 3)} {m : ℕ}
    (h : m + 1 ≤ lookupQTrie (qtState u) q) :
    2 * m + q.length ≤ u.length := by
  obtain ⟨A, B, hc, hq, hm⟩ := (lookupQTrie_qtState_ge_iff u q m).mp h
  have hdisj : Disjoint A.toFinset B.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hc.disj x (List.mem_toFinset.mp hxA) (List.mem_toFinset.mp hxB)
  have hsub : A.toFinset ∪ B.toFinset ⊆ Finset.range u.length := by
    intro x hx
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_range] at hx ⊢
    rcases hx with hx | hx
    · exact hc.ltA x hx
    · exact hc.ltB x hx
  have hcard : A.length + B.length ≤ u.length := by
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup (pairwise_lt_nodup hc.pairwiseA),
      List.toFinset_card_of_nodup (pairwise_lt_nodup hc.pairwiseB), Finset.card_range] at hu
    exact hu
  have hqlen : q.length = A.length - B.length := by
    have := congrArg List.length hq
    simp only [prefixQueue, List.length_map, List.length_drop] at this
    exact this.symm
  have := hc.len_le
  omega

end QueueInvariant

end Papers.arxiv_2112_14197
