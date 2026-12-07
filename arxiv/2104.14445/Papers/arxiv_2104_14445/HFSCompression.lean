module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kirst, Dominique Larchey-Wendling,
   "Trakhtenbrot's Theorem in Coq: Finite Model Theory through the Constructive Lens",
   arXiv:2104.14445 (v5), https://arxiv.org/abs/2104.14445, DOI:
   https://doi.org/10.46298/lmcs-18(2:17)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_14445.FirstOrder
import all «Papers».arxiv_2104_14445.FirstOrder

/-!
# Compression of Relations to Binary Membership via Hereditarily Finite Sets

This module formalizes Section 4.4 of Kirst and Larchey-Wendling (`arXiv:2104.14445v5`):

1. Computable hereditarily finite sets on `ℕ` via Ackermann's encoding (`a ∈_A b` iff bit `a` of
   `b` is set), including extensionality, Kuratowski ordered pairs, finite tuples, Von Neumann
   ordinals, computable powersets, and iterated powersets.
2. First-order membership formulas over `binarySig` encoding extensional equality, pairs,
   ordered pairs, tuples, and tuple membership, with exact satisfaction characterizations.
3. The constructive realization theorem (`reln_hfs`) embedding any decidable `n`-ary relation on a
   finite discrete inhabited type into a finite membership structure.
4. The syntactic reduction `compressEncode` from `relSig n` to `binarySig`, together with both
   soundness (`FSAT' (relSig n) → FSAT' binarySig`) and completeness (`FSAT binarySig → FSAT`).

## Main declarations

- `Papers.arxiv_2104_14445.hfMem`, `hfSub`, `hfTrans`, `hfEmpty`, `hfSing`, `hfPair`, `hfOPair`
- `Papers.arxiv_2104_14445.hfTuple`, `hfVN`, `hfPowerset`, `hfPowersetIter`
- `Papers.arxiv_2104_14445.RelExtEq`, `RelIsPair`, `RelIsOPair`, `RelIsTuple`, `RelIsTupleIn`
- `Papers.arxiv_2104_14445.mbEq`, `mbIsPair`, `mbIsOPair`, `mbIsTuple`, `mbIsTupleIn`
- `Papers.arxiv_2104_14445.RelnHFSResult`, `reln_hfs`
- `Papers.arxiv_2104_14445.compressEncodeAux`, `compressEncode`
- `Papers.arxiv_2104_14445.compressEncode_sound`, `compressEncode_complete_fsat`
- `Papers.arxiv_2104_14445.compress_relations_fsat'_to_fsat'`
-/

public section

namespace Papers.arxiv_2104_14445

universe u v w

/-! ### Ackermann Coding of Hereditarily Finite Sets -/

/-- Ackermann set membership on natural numbers: `a ∈_A b` holds iff bit `a` of `b` is `1`. -/
def hfMem (a b : ℕ) : Prop :=
  b.testBit a = true

/-- Definitional equation for `hfMem`. -/
theorem hfMem_def : hfMem = fun a b => b.testBit a = true := by rfl

/-- Characterization of Ackermann membership in terms of `Nat.testBit`. -/
theorem hfMem_iff (a b : ℕ) : hfMem a b ↔ b.testBit a = true := Iff.rfl

/-- Constructive decidability of Ackermann membership. -/
scoped instance instDecidableHfMem (a b : ℕ) : Decidable (hfMem a b) :=
  inferInstanceAs (Decidable (b.testBit a = true))

/-- Ackermann subset relation: every Ackermann member of `a` is an Ackermann member of `b`. -/
def hfSub (a b : ℕ) : Prop :=
  ∀ z, hfMem z a → hfMem z b

/-- Definitional equation for `hfSub`. -/
theorem hfSub_def : hfSub = fun a b => ∀ z, hfMem z a → hfMem z b := by rfl

/-- Characterization of `hfSub`. -/
theorem hfSub_iff (a b : ℕ) : hfSub a b ↔ ∀ z, hfMem z a → hfMem z b := Iff.rfl

/-- Reflexivity of `hfSub`. -/
theorem hfSub_refl (a : ℕ) : hfSub a a :=
  fun _ hz => hz

/-- Transitivity of `hfSub`. -/
theorem hfSub_trans {a b c : ℕ} (hab : hfSub a b) (hbc : hfSub b c) : hfSub a c :=
  fun z hz => hbc z (hab z hz)

/-- Transitivity predicate for hereditarily finite sets: members of members are members. -/
def hfTrans (s : ℕ) : Prop :=
  ∀ a b, hfMem a s → hfMem b a → hfMem b s

/-- Definitional equation for `hfTrans`. -/
theorem hfTrans_def : hfTrans = fun s => ∀ a b, hfMem a s → hfMem b a → hfMem b s := by rfl

/-- Equivalent formulation of transitivity in terms of `hfSub`. -/
theorem hfTrans_iff_mem_sub (s : ℕ) : hfTrans s ↔ ∀ a, hfMem a s → hfSub a s :=
  ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩

/-- Extensionality for Ackermann-encoded hereditarily finite sets. -/
theorem hfMem_ext {a b : ℕ} (h : ∀ z, hfMem z a ↔ hfMem z b) : a = b :=
  Nat.eq_of_testBit_eq fun z => Bool.eq_iff_iff.mpr (h z)

/-- Antisymmetry of `hfSub`. -/
theorem hfSub_antisymm {a b : ℕ} (hab : hfSub a b) (hba : hfSub b a) : a = b :=
  hfMem_ext fun z => ⟨hab z, hba z⟩

/-- Strict numerical bound: any Ackermann member `a` of `b` satisfies `a < b`. -/
theorem lt_of_hfMem {a b : ℕ} (h : hfMem a b) : a < b := by
  have hle : 2 ^ a ≤ b := by
    rcases Nat.lt_or_ge b (2 ^ a) with hlt | hge
    · have hf : b.testBit a = false := Nat.testBit_lt_two_pow hlt
      rw [hfMem_iff] at h
      simp [h] at hf
    · exact hge
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self hle

/-- Numerical bound for subsets: `hfSub a b` implies `a ≤ b`. -/
theorem le_of_hfSub {a b : ℕ} (h : hfSub a b) : a ≤ b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have ha : a = 0 := hfMem_ext fun z => by
        constructor
        · intro hz
          exact absurd (h z hz) (by simp [hfMem_iff])
        · intro hz
          exact absurd hz (by simp [hfMem_iff])
      omega
    · have hsub2 : hfSub (a / 2) (b / 2) := by
        intro z hz
        rw [hfMem_iff, Nat.testBit_div_two] at hz ⊢
        exact h (z + 1) hz
      have hdiv : a / 2 ≤ b / 2 := ih (b / 2) (Nat.div_lt_self hbpos (by omega)) hsub2
      have hmod : a % 2 ≤ b % 2 := by
        have hlt : a % 2 < 2 := Nat.mod_lt a (by omega)
        by_cases ha0 : a % 2 = 0
        · omega
        · have ha1 : a % 2 = 1 := by omega
          have h0 : hfMem 0 a := by simp [hfMem_iff, Nat.testBit_zero, ha1]
          have hb0 := h 0 h0
          simp only [hfMem_iff, Nat.testBit_zero, decide_eq_true_eq] at hb0
          omega
      have haeq := Nat.div_add_mod a 2
      have hbeq := Nat.div_add_mod b 2
      omega

/-- The empty hereditarily finite set `∅`, coded as `0`. -/
def hfEmpty : ℕ := 0

/-- Definitional equation for `hfEmpty`. -/
theorem hfEmpty_def : hfEmpty = 0 := by rfl

/-- Nothing is a member of `hfEmpty`. -/
@[simp]
theorem not_hfMem_empty (z : ℕ) : ¬ hfMem z hfEmpty := by
  simp [hfMem_iff, hfEmpty]

/-- Nothing is a member of `0`. -/
@[simp]
theorem not_hfMem_zero (z : ℕ) : ¬ hfMem z 0 := by
  simp [hfMem_iff]

/-- `hfEmpty` is a subset of every set. -/
theorem hfEmpty_sub (a : ℕ) : hfSub hfEmpty a :=
  fun z hz => absurd hz (not_hfMem_empty z)

/-- `hfEmpty` is a transitive set. -/
theorem hfTrans_empty : hfTrans hfEmpty :=
  fun a _ ha => absurd ha (not_hfMem_empty a)

/-- The singleton set `{a}`, coded as `2 ^ a`. -/
def hfSing (a : ℕ) : ℕ :=
  2 ^ a

/-- Definitional equation for `hfSing`. -/
theorem hfSing_def (a : ℕ) : hfSing a = 2 ^ a := by rfl

/-- Membership characterization for singletons. -/
@[simp]
theorem hfMem_sing_iff (z a : ℕ) : hfMem z (hfSing a) ↔ z = a := by
  rw [hfMem_iff, hfSing, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

/-- Injectivity of `hfSing`. -/
theorem hfSing_inj {a b : ℕ} (h : hfSing a = hfSing b) : a = b := by
  have hz : hfMem a (hfSing b) := by
    rw [← h]
    exact (hfMem_sing_iff a a).mpr rfl
  exact (hfMem_sing_iff a b).mp hz

/-- The unordered pair `{a, b}`, coded as `2 ^ a ||| 2 ^ b`. -/
def hfPair (a b : ℕ) : ℕ :=
  (2 ^ a) ||| (2 ^ b)

/-- Definitional equation for `hfPair`. -/
theorem hfPair_def (a b : ℕ) : hfPair a b = (2 ^ a) ||| (2 ^ b) := by rfl

/-- Membership characterization for unordered pairs. -/
@[simp]
theorem hfMem_pair_iff (z a b : ℕ) : hfMem z (hfPair a b) ↔ z = a ∨ z = b := by
  rw [hfMem_iff, hfPair, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm),
    fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩

/-- A diagonal pair `{a, a}` equals `{a}`. -/
theorem hfPair_self (a : ℕ) : hfPair a a = hfSing a :=
  hfMem_ext fun z => by simp

/-- Symmetry of unordered pairs. -/
theorem hfPair_comm (a b : ℕ) : hfPair a b = hfPair b a :=
  hfMem_ext fun z => by simp [or_comm]

/-- Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`. -/
def hfOPair (a b : ℕ) : ℕ :=
  hfPair (hfSing a) (hfPair a b)

/-- Definitional equation for `hfOPair`. -/
theorem hfOPair_def (a b : ℕ) : hfOPair a b = hfPair (hfSing a) (hfPair a b) := by rfl

/-- Membership characterization for Kuratowski ordered pairs. -/
@[simp]
theorem hfMem_oPair_iff (z a b : ℕ) : hfMem z (hfOPair a b) ↔ z = hfSing a ∨ z = hfPair a b := by
  simp [hfOPair]

/-- Injectivity of Kuratowski ordered pairs. -/
theorem hfOPair_inj {a b c d : ℕ} (h : hfOPair a b = hfOPair c d) : a = c ∧ b = d := by
  have ha : hfSing a = hfSing c ∨ hfSing a = hfPair c d :=
    (hfMem_oPair_iff (hfSing a) c d).mp
      (h ▸ (hfMem_oPair_iff (hfSing a) a b).mpr (Or.inl rfl))
  rcases ha with hac | hpair
  · have ha_eq_c : a = c := hfSing_inj hac
    rw [← ha_eq_c] at h
    have hpb : hfPair a b = hfSing a ∨ hfPair a b = hfPair a d :=
      (hfMem_oPair_iff (hfPair a b) a d).mp
        (h ▸ (hfMem_oPair_iff (hfPair a b) a b).mpr (Or.inr rfl))
    rcases hpb with hb1 | hb2
    · have hb_eq_a : b = a :=
        (hfMem_sing_iff b a).mp (hb1 ▸ (hfMem_pair_iff b a b).mpr (Or.inr rfl))
      have hpd : hfPair a d = hfSing a ∨ hfPair a d = hfPair a b :=
        (hfMem_oPair_iff (hfPair a d) a b).mp
          (h.symm ▸ (hfMem_oPair_iff (hfPair a d) a d).mpr (Or.inr rfl))
      rcases hpd with hd1 | hd2
      · have hd_eq_a : d = a :=
          (hfMem_sing_iff d a).mp (hd1 ▸ (hfMem_pair_iff d a d).mpr (Or.inr rfl))
        exact ⟨ha_eq_c, hb_eq_a.trans hd_eq_a.symm⟩
      · have hd_mem : d = a ∨ d = b :=
          (hfMem_pair_iff d a b).mp (hd2 ▸ (hfMem_pair_iff d a d).mpr (Or.inr rfl))
        rcases hd_mem with rfl | rfl
        · exact ⟨ha_eq_c, hb_eq_a⟩
        · exact ⟨ha_eq_c, rfl⟩
    · have hb_mem : b = a ∨ b = d :=
        (hfMem_pair_iff b a d).mp (hb2 ▸ (hfMem_pair_iff b a b).mpr (Or.inr rfl))
      rcases hb_mem with rfl | rfl
      · have hpd : hfPair b d = hfSing b := by rw [← hb2, hfPair_self]
        have hd_eq_b : d = b :=
          (hfMem_sing_iff d b).mp (hpd ▸ (hfMem_pair_iff d b d).mpr (Or.inr rfl))
        exact ⟨ha_eq_c, hd_eq_b.symm⟩
      · exact ⟨ha_eq_c, rfl⟩
  · have hc_eq_a : c = a :=
      (hfMem_sing_iff c a).mp (hpair.symm ▸ (hfMem_pair_iff c c d).mpr (Or.inl rfl))
    have hd_eq_a : d = a :=
      (hfMem_sing_iff d a).mp (hpair.symm ▸ (hfMem_pair_iff d c d).mpr (Or.inr rfl))
    rw [hc_eq_a, hd_eq_a] at h
    have hpb : hfPair a b = hfSing a ∨ hfPair a b = hfPair a a :=
      (hfMem_oPair_iff (hfPair a b) a a).mp
        (h ▸ (hfMem_oPair_iff (hfPair a b) a b).mpr (Or.inr rfl))
    have hb_eq_a : b = a := by
      rcases hpb with h1 | h2
      · exact (hfMem_sing_iff b a).mp (h1 ▸ (hfMem_pair_iff b a b).mpr (Or.inr rfl))
      · rw [hfPair_self] at h2
        exact (hfMem_sing_iff b a).mp (h2 ▸ (hfMem_pair_iff b a b).mpr (Or.inr rfl))
    exact ⟨hc_eq_a.symm, hb_eq_a.trans hd_eq_a.symm⟩

/-- Right-nested encoding of a list of natural numbers as hereditarily finite tuples. -/
def hfTupleList : List ℕ → ℕ
  | [] => 0
  | x :: xs => hfOPair x (hfTupleList xs)

/-- Equation lemma for `hfTupleList` on the empty list. -/
@[simp]
theorem hfTupleList_nil : hfTupleList [] = 0 := by rfl

/-- Equation lemma for `hfTupleList` on a nonempty list. -/
@[simp]
theorem hfTupleList_cons (x : ℕ) (xs : List ℕ) :
    hfTupleList (x :: xs) = hfOPair x (hfTupleList xs) := by rfl

/-- Right-nested encoding of an `n`-tuple `Fin n → ℕ` as a hereditarily finite set. -/
def hfTuple : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => hfOPair (v 0) (hfTuple (fun i => v i.succ))

/-- `hfTuple` on length `0` is `0`. -/
@[simp]
theorem hfTuple_zero (v : Fin 0 → ℕ) : hfTuple v = 0 := by rfl

/-- `hfTuple` on length `n + 1` is the ordered pair of `v 0` and the tail tuple. -/
@[simp]
theorem hfTuple_succ {n : ℕ} (v : Fin (n + 1) → ℕ) :
    hfTuple v = hfOPair (v 0) (hfTuple (fun i => v i.succ)) := by rfl

/-- `hfTuple` coincides with `hfTupleList ∘ finToList`. -/
theorem hfTuple_eq_hfTupleList :
    ∀ {n : ℕ} (v : Fin n → ℕ), hfTuple v = hfTupleList (finToList v)
  | 0, _ => by rfl
  | _ + 1, v => by
    simp [finToList, hfTuple_eq_hfTupleList (fun i => v i.succ)]

/-- Injectivity of `hfTuple`. -/
theorem hfTuple_inj : ∀ {n : ℕ} {v w : Fin n → ℕ}, hfTuple v = hfTuple w → v = w
  | 0, _, _, _ => funext fun i => i.elim0
  | n + 1, v, w, h => by
    have ⟨h0, htail⟩ := hfOPair_inj h
    have hsucc : (fun i : Fin n => v i.succ) = (fun i : Fin n => w i.succ) := hfTuple_inj htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

/-- Von Neumann ordinal `ω_k` coded in Ackermann representation. -/
def hfVN : ℕ → ℕ
  | 0 => 0
  | k + 1 => hfVN k ||| 2 ^ (hfVN k)

/-- `hfVN 0 = 0`. -/
@[simp]
theorem hfVN_zero : hfVN 0 = 0 := by rfl

/-- `hfVN (k + 1) = hfVN k ||| 2 ^ (hfVN k)`. -/
@[simp]
theorem hfVN_succ (k : ℕ) : hfVN (k + 1) = hfVN k ||| 2 ^ (hfVN k) := by rfl

/-- Membership in the successor Von Neumann ordinal. -/
theorem hfMem_vn_succ_iff (z k : ℕ) : hfMem z (hfVN (k + 1)) ↔ hfMem z (hfVN k) ∨ z = hfVN k := by
  rw [hfMem_iff, hfVN_succ, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, hfMem_iff]
  exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr h2.symm),
    fun h => h.elim Or.inl (fun h2 => Or.inr h2.symm)⟩

/-- `hfVN` increases at each step. -/
theorem hfVN_lt_succ (k : ℕ) : hfVN k < hfVN (k + 1) :=
  lt_of_hfMem ((hfMem_vn_succ_iff (hfVN k) k).mpr (Or.inr rfl))

/-- `hfVN` is strictly monotonic. -/
theorem hfVN_strictMono {i j : ℕ} (h : i < j) : hfVN i < hfVN j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (hfVN_lt_succ j)
    · exact hfVN_lt_succ i

/-- `hfVN` is injective. -/
theorem hfVN_inj {i j : ℕ} (h : hfVN i = hfVN j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (hfVN_strictMono hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (hfVN_strictMono hgt))

/-- Exact characterization of members of `hfVN k`. -/
theorem hfMem_vn_iff (z k : ℕ) : hfMem z (hfVN k) ↔ ∃ j < k, z = hfVN j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hfMem_vn_succ_iff, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, rfl⟩
      · exact Or.inr rfl

/-- Every Von Neumann ordinal `hfVN k` is a transitive set. -/
theorem hfTrans_vn (k : ℕ) : hfTrans (hfVN k) := by
  induction k with
  | zero => exact hfTrans_empty
  | succ k ih =>
    intro a b ha hb
    rw [hfMem_vn_succ_iff] at ha ⊢
    rcases ha with hak | rfl
    · exact Or.inl (ih a b hak hb)
    · exact Or.inl hb

/-- `0` is an Ackermann member of `hfVN k` whenever `0 < k`. -/
theorem hfMem_zero_vn {k : ℕ} (hk : 0 < k) : hfMem 0 (hfVN k) :=
  (hfMem_vn_iff 0 k).mpr ⟨0, hk, rfl⟩

/-- Bit characterization for `List.foldl` inserting powers of `2`. -/
private lemma testBit_foldl_or_two_pow {α : Type _} (f : α → ℕ) (P : α → Bool)
    (l : List α) (acc z : ℕ) :
    (l.foldl (fun a x => if P x then a ||| 2 ^ f x else a) acc).testBit z = true ↔
      acc.testBit z = true ∨ ∃ x ∈ l, P x = true ∧ f x = z := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih]
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro ((ha | hxz) | ⟨y, hy, hpy, hfy⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hx, hxz⟩
        · exact Or.inr ⟨y, Or.inr hy, hpy, hfy⟩
      · rintro (ha | ⟨y, rfl | hy, hpy, hfy⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hfy)
        · exact Or.inr ⟨y, hy, hpy, hfy⟩
    · have hxf : P x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (ha | ⟨y, hy, hpy, hfy⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨y, Or.inr hy, hpy, hfy⟩
      · rintro (ha | ⟨y, rfl | hy, hpy, hfy⟩)
        · exact Or.inl ha
        · exact absurd hpy hx
        · exact Or.inr ⟨y, hy, hpy, hfy⟩

private lemma and_eq_self_iff_hfSub (m s : ℕ) : m &&& s = m ↔ hfSub m s := by
  constructor
  · intro h z hz
    have ht : (m &&& s).testBit z = m.testBit z := by rw [h]
    rw [Nat.testBit_and] at ht
    rw [hfMem_iff] at hz ⊢
    rw [hz, Bool.true_and] at ht
    exact ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_and]
    cases hm : m.testBit z
    · simp
    · have hs := h z ((hfMem_iff z m).mpr hm)
      rw [hfMem_iff] at hs
      simp [hs]

/-- Computable powerset of an Ackermann-encoded hereditarily finite set `s`. -/
def hfPowerset (s : ℕ) : ℕ :=
  (List.range (s + 1)).foldl (fun acc m => if m &&& s = m then acc ||| 2 ^ m else acc) 0

/-- Definitional equation for `hfPowerset`. -/
theorem hfPowerset_def (s : ℕ) :
    hfPowerset s =
      (List.range (s + 1)).foldl
        (fun acc m => if m &&& s = m then acc ||| 2 ^ m else acc) 0 := by rfl

/-- A set `m` is an Ackermann member of `hfPowerset s` iff `m` is an Ackermann subset of `s`. -/
@[simp]
theorem hfMem_powerset_iff (m s : ℕ) : hfMem m (hfPowerset s) ↔ hfSub m s := by
  rw [hfMem_iff, hfPowerset]
  have hfold := testBit_foldl_or_two_pow id (fun k => decide (k &&& s = k))
    (List.range (s + 1)) 0 m
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, decide_eq_true_eq, id_eq,
    List.mem_range] at hfold
  constructor
  · intro h
    obtain ⟨k, _, hks, rfl⟩ := hfold.mp h
    exact (and_eq_self_iff_hfSub k s).mp hks
  · intro hsub
    apply hfold.mpr
    refine ⟨m, Nat.lt_succ_of_le (le_of_hfSub hsub), (and_eq_self_iff_hfSub m s).mpr hsub, rfl⟩

/-- The powerset of a transitive set is transitive. -/
theorem hfTrans_powerset {s : ℕ} (hs : hfTrans s) : hfTrans (hfPowerset s) := by
  intro a b ha hb
  rw [hfMem_powerset_iff] at ha ⊢
  have hbs : hfMem b s := ha b hb
  exact fun c hc => hs b c hbs hc

/-- Any transitive set is a subset of its powerset. -/
theorem hfSub_powerset {s : ℕ} (hs : hfTrans s) : hfSub s (hfPowerset s) := by
  intro a ha
  rw [hfMem_powerset_iff]
  exact fun b hb => hs a b ha hb

/-- Every set is an Ackermann member of its powerset. -/
theorem hfMem_self_powerset (s : ℕ) : hfMem s (hfPowerset s) :=
  (hfMem_powerset_iff s s).mpr (hfSub_refl s)

/-- If `a ∈_A s`, then `{a} ∈_A hfPowerset s`. -/
theorem hfMem_sing_powerset {s a : ℕ} (ha : hfMem a s) : hfMem (hfSing a) (hfPowerset s) := by
  rw [hfMem_powerset_iff]
  intro z hz
  rw [hfMem_sing_iff] at hz
  subst hz
  exact ha

/-- If `a, b ∈_A s`, then `{a, b} ∈_A hfPowerset s`. -/
theorem hfMem_pair_powerset {s a b : ℕ} (ha : hfMem a s) (hb : hfMem b s) :
    hfMem (hfPair a b) (hfPowerset s) := by
  rw [hfMem_powerset_iff]
  intro z hz
  rw [hfMem_pair_iff] at hz
  rcases hz with rfl | rfl <;> assumption

/-- If `a, b ∈_A s`, then `(a, b) ∈_A hfPowerset (hfPowerset s)`. -/
theorem hfMem_oPair_powerset {s a b : ℕ} (ha : hfMem a s) (hb : hfMem b s) :
    hfMem (hfOPair a b) (hfPowerset (hfPowerset s)) := by
  rw [hfMem_powerset_iff]
  intro z hz
  rw [hfMem_oPair_iff] at hz
  rcases hz with rfl | rfl
  · exact hfMem_sing_powerset ha
  · exact hfMem_pair_powerset ha hb

/-- Iterated computable powerset `hfPowerset^[k] s`. -/
def hfPowersetIter (k s : ℕ) : ℕ :=
  hfPowerset^[k] s

/-- Base case of `hfPowersetIter`. -/
@[simp]
theorem hfPowersetIter_zero (s : ℕ) : hfPowersetIter 0 s = s := by rfl

/-- Step equation for `hfPowersetIter`. -/
@[simp]
theorem hfPowersetIter_succ (k s : ℕ) :
    hfPowersetIter (k + 1) s = hfPowerset (hfPowersetIter k s) :=
  Function.iterate_succ_apply' hfPowerset k s

/-- Iterated powersets preserve transitivity. -/
theorem hfTrans_powersetIter {s : ℕ} (hs : hfTrans s) : ∀ k, hfTrans (hfPowersetIter k s)
  | 0 => hs
  | k + 1 => by
    rw [hfPowersetIter_succ]
    exact hfTrans_powerset (hfTrans_powersetIter hs k)

/-- One powerset step expands a transitive set. -/
theorem hfSub_powersetIter_succ {s : ℕ} (hs : hfTrans s) (k : ℕ) :
    hfSub (hfPowersetIter k s) (hfPowersetIter (k + 1) s) := by
  rw [hfPowersetIter_succ]
  exact hfSub_powerset (hfTrans_powersetIter hs k)

/-- Monotonicity of iterated powersets over a transitive base set. -/
theorem hfSub_powersetIter_mono {s : ℕ} (hs : hfTrans s) {j k : ℕ} (h : j ≤ k) :
    hfSub (hfPowersetIter j s) (hfPowersetIter k s) := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact hfSub_refl _
  | succ k ih =>
    rcases Nat.le_or_eq_of_le_succ h with hle | rfl
    · exact hfSub_trans (ih hle) (hfSub_powersetIter_succ hs k)
    · exact hfSub_refl _

/-- If `z ∈_A hfPowersetIter j s` and `j ≤ k` with `hfTrans s`, then `z ∈_A hfPowersetIter k s`. -/
theorem hfMem_powersetIter_of_le {s z j k : ℕ} (hs : hfTrans s) (hjk : j ≤ k)
    (hz : hfMem z (hfPowersetIter j s)) : hfMem z (hfPowersetIter k s) :=
  hfSub_powersetIter_mono hs hjk z hz

/-- Any `n`-tuple of elements of a transitive set `d` with `0 ∈_A d` lies in
`hfPowersetIter (2 * n) d`. -/
theorem hfMem_tuple_powersetIter {d : ℕ} (hd : hfTrans d) (h0 : hfMem 0 d) :
    ∀ {n : ℕ} (v : Fin n → ℕ), (∀ i, hfMem (v i) d) →
      hfMem (hfTuple v) (hfPowersetIter (2 * n) d)
  | 0, _, _ => by simpa using h0
  | n + 1, v, hv => by
    have htail : hfMem (hfTuple (fun i => v i.succ)) (hfPowersetIter (2 * n) d) :=
      hfMem_tuple_powersetIter hd h0 (fun i => v i.succ) (fun i => hv i.succ)
    have hv0 : hfMem (v 0) (hfPowersetIter (2 * n) d) :=
      hfMem_powersetIter_of_le hd (Nat.zero_le _) (hv 0)
    have hstep := hfMem_oPair_powerset hv0 htail
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, hfPowersetIter_succ, hfPowersetIter_succ]
    exact hstep

/-- If `a ∈_A hfPowersetIter k d`, then `{a} ∈_A hfPowersetIter (k + 1) d`. -/
theorem hfMem_sing_powersetIter {d k a : ℕ} (ha : hfMem a (hfPowersetIter k d)) :
    hfMem (hfSing a) (hfPowersetIter (k + 1) d) := by
  rw [hfPowersetIter_succ]
  exact hfMem_sing_powerset ha

/-- If `a, b ∈_A hfPowersetIter k d`, then `{a, b} ∈_A hfPowersetIter (k + 1) d`. -/
theorem hfMem_pair_powersetIter {d k a b : ℕ} (ha : hfMem a (hfPowersetIter k d))
    (hb : hfMem b (hfPowersetIter k d)) :
    hfMem (hfPair a b) (hfPowersetIter (k + 1) d) := by
  rw [hfPowersetIter_succ]
  exact hfMem_pair_powerset ha hb

/-- If `a, b ∈_A hfPowersetIter k d`, then `(a, b) ∈_A hfPowersetIter (k + 2) d`. -/
theorem hfMem_oPair_powersetIter {d k a b : ℕ} (ha : hfMem a (hfPowersetIter k d))
    (hb : hfMem b (hfPowersetIter k d)) :
    hfMem (hfOPair a b) (hfPowersetIter (k + 2) d) := by
  rw [hfPowersetIter_succ, hfPowersetIter_succ]
  exact hfMem_oPair_powerset ha hb

/-! ### First-Order Membership Formulas and Semantic Predicates -/

/-- Extensional equality in a binary relation `mem`. -/
def RelExtEq {Y : Type w} (mem : Y → Y → Prop) (x y : Y) : Prop :=
  ∀ z, mem z x ↔ mem z y

/-- Definitional equation for `RelExtEq`. -/
theorem RelExtEq_def {Y : Type w} (mem : Y → Y → Prop) :
    RelExtEq mem = fun x y => ∀ z, mem z x ↔ mem z y := by rfl

/-- Characterization of `RelExtEq`. -/
theorem relExtEq_iff {Y : Type w} (mem : Y → Y → Prop) (x y : Y) :
    RelExtEq mem x y ↔ ∀ z, mem z x ↔ mem z y := Iff.rfl

/-- Semantic unordered pair predicate `p ≡ {x, y}` modulo extensional equality. -/
def RelIsPair {Y : Type w} (mem : Y → Y → Prop) (p x y : Y) : Prop :=
  ∀ a, mem a p ↔ RelExtEq mem a x ∨ RelExtEq mem a y

/-- Definitional equation for `RelIsPair`. -/
theorem RelIsPair_def {Y : Type w} (mem : Y → Y → Prop) :
    RelIsPair mem = fun p x y => ∀ a, mem a p ↔ RelExtEq mem a x ∨ RelExtEq mem a y := by rfl

/-- Semantic Kuratowski ordered pair predicate `p ≡ (x, y)`. -/
def RelIsOPair {Y : Type w} (mem : Y → Y → Prop) (p x y : Y) : Prop :=
  ∃ a b, RelIsPair mem a x x ∧ RelIsPair mem b x y ∧ RelIsPair mem p a b

/-- Definitional equation for `RelIsOPair`. -/
theorem RelIsOPair_def {Y : Type w} (mem : Y → Y → Prop) :
    RelIsOPair mem = fun p x y =>
      ∃ a b, RelIsPair mem a x x ∧ RelIsPair mem b x y ∧ RelIsPair mem p a b := by rfl

/-- Semantic tuple representation predicate `t ≡ vs`. -/
def RelIsTuple {Y : Type w} (mem : Y → Y → Prop) (t : Y) : List Y → Prop
  | [] => ∀ a, ¬ mem a t
  | x :: vs => ∃ p, RelIsOPair mem t x p ∧ RelIsTuple mem p vs

/-- Base equation for `RelIsTuple`. -/
theorem relIsTuple_nil {Y : Type w} (mem : Y → Y → Prop) (t : Y) :
    RelIsTuple mem t [] ↔ ∀ a, ¬ mem a t := Iff.rfl

/-- Cons equation for `RelIsTuple`. -/
theorem relIsTuple_cons {Y : Type w} (mem : Y → Y → Prop) (t x : Y) (vs : List Y) :
    RelIsTuple mem t (x :: vs) ↔ ∃ p, RelIsOPair mem t x p ∧ RelIsTuple mem p vs := Iff.rfl

/-- Semantic tuple membership predicate `vs ∈ r`. -/
def RelIsTupleIn {Y : Type w} (mem : Y → Y → Prop) (vs : List Y) (r : Y) : Prop :=
  ∃ t, RelIsTuple mem t vs ∧ mem t r

/-- Characterization of `RelIsTupleIn`. -/
theorem relIsTupleIn_iff {Y : Type w} (mem : Y → Y → Prop) (vs : List Y) (r : Y) :
    RelIsTupleIn mem vs r ↔ ∃ t, RelIsTuple mem t vs ∧ mem t r := Iff.rfl

/-- Constructive decidability of `RelExtEq` on a list-finite type. -/
def decidableRelExtEq {Y : Type w} (hfin : ListFinite Y) {mem : Y → Y → Prop}
    (hdec : ∀ a b, Decidable (mem a b)) (x y : Y) : Decidable (RelExtEq mem x y) :=
  hfin.decidableForall fun z =>
    let _ := hdec z x
    let _ := hdec z y
    inferInstanceAs (Decidable (mem z x ↔ mem z y))

/-- Constructive decidability of `RelIsPair` on a list-finite type. -/
def decidableRelIsPair {Y : Type w} (hfin : ListFinite Y) {mem : Y → Y → Prop}
    (hdec : ∀ a b, Decidable (mem a b)) (p x y : Y) : Decidable (RelIsPair mem p x y) :=
  hfin.decidableForall fun a =>
    let _ := hdec a p
    let _ := decidableRelExtEq hfin hdec a x
    let _ := decidableRelExtEq hfin hdec a y
    inferInstanceAs (Decidable (mem a p ↔ RelExtEq mem a x ∨ RelExtEq mem a y))

/-- Constructive decidability of `RelIsOPair` on a list-finite type. -/
def decidableRelIsOPair {Y : Type w} (hfin : ListFinite Y) {mem : Y → Y → Prop}
    (hdec : ∀ a b, Decidable (mem a b)) (p x y : Y) : Decidable (RelIsOPair mem p x y) :=
  hfin.decidableExists fun a =>
    hfin.decidableExists fun b =>
      let _ := decidableRelIsPair hfin hdec a x x
      let _ := decidableRelIsPair hfin hdec b x y
      let _ := decidableRelIsPair hfin hdec p a b
      inferInstanceAs (Decidable (RelIsPair mem a x x ∧ RelIsPair mem b x y ∧
        RelIsPair mem p a b))

/-- Constructive decidability of `RelIsTuple` on a list-finite type. -/
def decidableRelIsTuple {Y : Type w} (hfin : ListFinite Y) {mem : Y → Y → Prop}
    (hdec : ∀ a b, Decidable (mem a b)) (t : Y) :
    ∀ vs : List Y, Decidable (RelIsTuple mem t vs)
  | [] =>
    hfin.decidableForall fun a =>
      let _ := hdec a t
      inferInstanceAs (Decidable (¬ mem a t))
  | x :: vs =>
    hfin.decidableExists fun p =>
      let _ := decidableRelIsOPair hfin hdec t x p
      let _ := decidableRelIsTuple hfin hdec p vs
      inferInstanceAs (Decidable (RelIsOPair mem t x p ∧ RelIsTuple mem p vs))

/-- Constructive decidability of `RelIsTupleIn` on a list-finite type. -/
def decidableRelIsTupleIn {Y : Type w} (hfin : ListFinite Y) {mem : Y → Y → Prop}
    (hdec : ∀ a b, Decidable (mem a b)) (vs : List Y) (r : Y) :
    Decidable (RelIsTupleIn mem vs r) :=
  hfin.decidableExists fun t =>
    let _ := decidableRelIsTuple hfin hdec t vs
    let _ := hdec t r
    inferInstanceAs (Decidable (RelIsTuple mem t vs ∧ mem t r))

/-- Atomic membership formula `x ∈ y` over `binarySig`. -/
def memAtom (x y : ℕ) : FOForm binarySig :=
  .atom () (vec2 rfl (.var x) (.var y))

/-- Binary membership relation extracted from a `binarySig`-model `M`. -/
def evalMem {Y : Type w} (M : FOModel binarySig Y) (a b : Y) : Prop :=
  (memAtom 0 1).Sat M (deBruijnExt a (fun _ => b))

/-- Definitional characterization of `evalMem`. -/
theorem evalMem_def {Y : Type w} (M : FOModel binarySig Y) (a b : Y) :
    evalMem M a b ↔ (memAtom 0 1).Sat M (deBruijnExt a (fun _ => b)) := Iff.rfl

private lemma evalMem_iff_evalPred {Y : Type w} (M : FOModel binarySig Y) (a b : Y) :
    evalMem M a b ↔ vec2 rfl a b ∈ M.evalPred () := by
  rw [evalMem, memAtom]
  refine (FOForm.sat_atom M (deBruijnExt a fun _ => b) () _).trans (iff_of_eq ?_)
  refine congrArg (· ∈ M.evalPred ()) ?_
  funext i
  have hcomp := congrFun (vec2_comp (rfl : binarySig.arPreds () = 2)
    (FOTerm.eval M (deBruijnExt a fun _ => b)) (FOTerm.var 0) (.var 1)) i
  simp only [FOTerm.eval_var, deBruijnExt_zero, deBruijnExt_succ] at hcomp
  exact hcomp

/-- Extensional equality formula `x ≈ y` over `binarySig`. -/
def mbEq (x y : ℕ) : FOForm binarySig :=
  .all (.iff (memAtom 0 (x + 1)) (memAtom 0 (y + 1)))

/-- Unordered pair formula `p ≡ {x, y}` over `binarySig`. -/
def mbIsPair (p x y : ℕ) : FOForm binarySig :=
  .all (.iff (memAtom 0 (p + 1)) (.disj (mbEq 0 (x + 1)) (mbEq 0 (y + 1))))

/-- Kuratowski ordered pair formula `p ≡ (x, y)` over `binarySig`. -/
def mbIsOPair (p x y : ℕ) : FOForm binarySig :=
  .ex (.ex (.conj (mbIsPair 1 (x + 2) (x + 2))
    (.conj (mbIsPair 0 (x + 2) (y + 2)) (mbIsPair (p + 2) 1 0))))

/-- Recursive tuple formula `t ≡ vs` over `binarySig`. -/
def mbIsTuple : ℕ → List ℕ → FOForm binarySig
  | t, [] => .all (.neg (memAtom 0 (t + 1)))
  | t, x :: vs => .ex (.conj (mbIsOPair (t + 1) (x + 1) 0) (mbIsTuple 0 (vs.map (· + 1))))
termination_by _ vs => vs.length

/-- Tuple membership formula `vs ∈ r` over `binarySig`. -/
def mbIsTupleIn (vs : List ℕ) (r : ℕ) : FOForm binarySig :=
  .ex (.conj (mbIsTuple 0 (vs.map (· + 1))) (memAtom 0 (r + 1)))

/-- Satisfaction of `memAtom x y`. -/
@[simp]
theorem sat_memAtom {Y : Type w} (M : FOModel binarySig Y) (ρ : ℕ → Y) (x y : ℕ) :
    (memAtom x y).Sat M ρ ↔ evalMem M (ρ x) (ρ y) := by
  rw [evalMem_iff_evalPred, memAtom]
  refine (FOForm.sat_atom M ρ () _).trans (iff_of_eq ?_)
  refine congrArg (· ∈ M.evalPred ()) ?_
  funext i
  have hcomp := congrFun (vec2_comp (rfl : binarySig.arPreds () = 2)
    (FOTerm.eval M ρ) (FOTerm.var x) (.var y)) i
  simp only [FOTerm.eval_var] at hcomp
  exact hcomp

/-- Satisfaction of `mbEq x y`. -/
@[simp]
theorem sat_mbEq {Y : Type w} (M : FOModel binarySig Y) (ρ : ℕ → Y) (x y : ℕ) :
    (mbEq x y).Sat M ρ ↔ RelExtEq (evalMem M) (ρ x) (ρ y) := by
  simp [mbEq, RelExtEq]

/-- Satisfaction of `mbIsPair p x y`. -/
@[simp]
theorem sat_mbIsPair {Y : Type w} (M : FOModel binarySig Y) (ρ : ℕ → Y) (p x y : ℕ) :
    (mbIsPair p x y).Sat M ρ ↔ RelIsPair (evalMem M) (ρ p) (ρ x) (ρ y) := by
  simp [mbIsPair, RelIsPair]

/-- Satisfaction of `mbIsOPair p x y`. -/
@[simp]
theorem sat_mbIsOPair {Y : Type w} (M : FOModel binarySig Y) (ρ : ℕ → Y) (p x y : ℕ) :
    (mbIsOPair p x y).Sat M ρ ↔ RelIsOPair (evalMem M) (ρ p) (ρ x) (ρ y) := by
  simp [mbIsOPair, RelIsOPair]

/-- Satisfaction of `mbIsTuple t vs`. -/
@[simp]
theorem sat_mbIsTuple {Y : Type w} (M : FOModel binarySig Y) :
    ∀ (vs : List ℕ) (ρ : ℕ → Y) (t : ℕ),
      (mbIsTuple t vs).Sat M ρ ↔ RelIsTuple (evalMem M) (ρ t) (vs.map ρ) := by
  intro vs
  induction hlen : vs.length using Nat.strong_induction_on generalizing vs with
  | ind k ih =>
    intro ρ t
    cases vs with
    | nil =>
      rw [mbIsTuple]
      simp [RelIsTuple]
    | cons x xs =>
      rw [mbIsTuple]
      simp only [FOForm.sat_ex, FOForm.sat_conj, sat_mbIsOPair, deBruijnExt_zero,
        deBruijnExt_succ, List.map_cons, RelIsTuple]
      have hlt : (xs.map (· + 1)).length < k := by
        simp only [List.length_map]
        simp only [List.length_cons] at hlen
        omega
      have hsub := fun p =>
        ih (xs.map (· + 1)).length hlt (xs.map (· + 1)) rfl (deBruijnExt p ρ) 0
      have hmap : ∀ p : Y, (xs.map (· + 1)).map (deBruijnExt p ρ) = xs.map ρ := by
        intro p
        simp [List.map_map, Function.comp_def]
      constructor
      · rintro ⟨p, hop, htail⟩
        have htail' := (hsub p).mp htail
        rw [hmap p] at htail'
        exact ⟨p, hop, htail'⟩
      · rintro ⟨p, hop, htail⟩
        refine ⟨p, hop, (hsub p).mpr ?_⟩
        rw [hmap p]
        exact htail

/-- Satisfaction of `mbIsTupleIn vs r`. -/
@[simp]
theorem sat_mbIsTupleIn {Y : Type w} (M : FOModel binarySig Y) (ρ : ℕ → Y)
    (vs : List ℕ) (r : ℕ) :
    (mbIsTupleIn vs r).Sat M ρ ↔ RelIsTupleIn (evalMem M) (vs.map ρ) (ρ r) := by
  simp only [mbIsTupleIn, FOForm.sat_ex, FOForm.sat_conj, sat_mbIsTuple, sat_memAtom,
    deBruijnExt_zero, deBruijnExt_succ, RelIsTupleIn]
  constructor
  · rintro ⟨t, ht, htr⟩
    have hmap : (vs.map (· + 1)).map (deBruijnExt t ρ) = vs.map ρ := by
      simp [List.map_map, Function.comp_def]
    rw [hmap] at ht
    exact ⟨t, ht, htr⟩
  · rintro ⟨t, ht, htr⟩
    refine ⟨t, ?_, htr⟩
    have hmap : (vs.map (· + 1)).map (deBruijnExt t ρ) = vs.map ρ := by
      simp [List.map_map, Function.comp_def]
    simpa [hmap] using ht

/-! ### Realizing `n`-ary Relations via Hereditarily Finite Sets -/

/-- Witness bundle for realizing a decidable `n`-ary relation `R` on `X` in a finite membership
structure `(Y, mem, d, r, i, s)`. -/
structure RelnHFSResult {X : Type u} {n : ℕ} (R : (Fin n → X) → Prop) : Type (max 1 u) where
  /-- Finite carrier type of the membership structure. -/
  Y : Type
  /-- Strong list-finiteness witness for `Y`. -/
  hfinY : ListFinite Y
  /-- Constructive decidable equality on `Y`. -/
  hdecY : DecidableEq Y
  /-- Boolean membership relation on `Y`. -/
  memB : Y → Y → Bool
  /-- Element of `Y` representing the domain `X`. -/
  d : Y
  /-- Element of `Y` representing the graph of `R`. -/
  r : Y
  /-- Embedding of `X` into `Y`. -/
  i : X → Y
  /-- Retraction from `Y` back to `X`. -/
  s : Y → X
  /-- Every embedded element lies in `d`. -/
  mem_i_d : ∀ x : X, memB (i x) d = true
  /-- Every member of `d` is in the image of `i`. -/
  exists_of_mem_d : ∀ y : Y, memB y d = true → ∃ x : X, y = i x
  /-- `s` is a left inverse of `i`. -/
  s_i : ∀ x : X, s (i x) = x
  /-- `R v` holds iff the tuple `i ∘ v` belongs to `r` in `(Y, mem)`. -/
  rel_iff_tupleIn : ∀ v : Fin n → X,
    R v ↔ RelIsTupleIn (fun a b => memB a b = true) (finToList (fun j => i (v j))) r

/-- Binary membership relation on `res.Y` induced by `res.memB`. -/
abbrev RelnHFSResult.mem {X : Type u} {n : ℕ} {R : (Fin n → X) → Prop}
    (res : RelnHFSResult R) (a b : res.Y) : Prop :=
  res.memB a b = true

/-- Constructive decidability of `RelnHFSResult.mem`. -/
abbrev RelnHFSResult.hdecMem {X : Type u} {n : ℕ} {R : (Fin n → X) → Prop}
    (res : RelnHFSResult R) (a b : res.Y) : Decidable (res.mem a b) :=
  inferInstanceAs (Decidable (res.memB a b = true))

private lemma finToList_map {α : Type _} {β : Type _} (f : α → β) :
    ∀ {n : ℕ} (v : Fin n → α), (finToList v).map f = finToList (fun j => f (v j))
  | 0, _ => rfl
  | _ + 1, v => by simp [finToList, finToList_map f (fun j => v j.succ)]

private lemma relExtEq_hfs_iff {p : ℕ} (hp : hfTrans p)
    (x y : {z : ℕ // p.testBit z = true}) :
    RelExtEq (fun a b : {z : ℕ // p.testBit z = true} => hfMem a.1 b.1) x y ↔ x = y := by
  constructor
  · intro h
    apply Subtype.ext
    apply hfMem_ext
    intro z
    constructor
    · intro hzx
      have hzp : hfMem z p := hp x.1 z ((hfMem_iff x.1 p).mpr x.2) hzx
      exact (h ⟨z, hzp⟩).mp hzx
    · intro hzy
      have hzp : hfMem z p := hp y.1 z ((hfMem_iff y.1 p).mpr y.2) hzy
      exact (h ⟨z, hzp⟩).mpr hzy
  · rintro rfl z
    exact Iff.rfl

private lemma relIsPair_hfs_iff {p : ℕ} (hp : hfTrans p)
    (q x y : {z : ℕ // p.testBit z = true}) :
    RelIsPair (fun a b : {z : ℕ // p.testBit z = true} => hfMem a.1 b.1) q x y ↔
      q.1 = hfPair x.1 y.1 := by
  constructor
  · intro h
    apply hfMem_ext
    intro z
    rw [hfMem_pair_iff]
    constructor
    · intro hzq
      have hzp : hfMem z p := hp q.1 z ((hfMem_iff q.1 p).mpr q.2) hzq
      have := (h ⟨z, hzp⟩).mp hzq
      rw [relExtEq_hfs_iff hp, relExtEq_hfs_iff hp] at this
      rcases this with hzx | hzy
      · exact Or.inl (congrArg Subtype.val hzx)
      · exact Or.inr (congrArg Subtype.val hzy)
    · rintro (rfl | rfl)
      · exact (h x).mpr (Or.inl ((relExtEq_hfs_iff hp x x).mpr rfl))
      · exact (h y).mpr (Or.inr ((relExtEq_hfs_iff hp y y).mpr rfl))
  · intro hq a
    rw [relExtEq_hfs_iff hp, relExtEq_hfs_iff hp, Subtype.ext_iff, Subtype.ext_iff]
    change hfMem a.1 q.1 ↔ a.1 = x.1 ∨ a.1 = y.1
    rw [hq, hfMem_pair_iff]

private lemma relIsOPair_hfs_iff {p : ℕ} (hp : hfTrans p)
    (q x y : {z : ℕ // p.testBit z = true}) :
    RelIsOPair (fun a b : {z : ℕ // p.testBit z = true} => hfMem a.1 b.1) q x y ↔
      q.1 = hfOPair x.1 y.1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hq⟩
    rw [relIsPair_hfs_iff hp] at ha hb hq
    rw [hq, ha, hb, hfPair_self, hfOPair]
  · intro hq
    have hqp : hfMem q.1 p := (hfMem_iff q.1 p).mpr q.2
    have hsing_mem : hfMem (hfSing x.1) p := by
      apply hp q.1 (hfSing x.1) hqp
      rw [hq, hfMem_oPair_iff]
      exact Or.inl rfl
    have hpair_mem : hfMem (hfPair x.1 y.1) p := by
      apply hp q.1 (hfPair x.1 y.1) hqp
      rw [hq, hfMem_oPair_iff]
      exact Or.inr rfl
    refine ⟨⟨hfSing x.1, hsing_mem⟩, ⟨hfPair x.1 y.1, hpair_mem⟩, ?_, ?_, ?_⟩
    · rw [relIsPair_hfs_iff hp, hfPair_self]
    · rw [relIsPair_hfs_iff hp]
    · rw [relIsPair_hfs_iff hp, hq, hfOPair]

private lemma relIsTuple_hfs_iff {p : ℕ} (hp : hfTrans p) :
    ∀ (vs : List {z : ℕ // p.testBit z = true}) (t : {z : ℕ // p.testBit z = true}),
      RelIsTuple (fun a b : {z : ℕ // p.testBit z = true} => hfMem a.1 b.1) t vs ↔
        t.1 = hfTupleList (vs.map Subtype.val)
  | [], t => by
    rw [relIsTuple_nil, List.map_nil, hfTupleList_nil]
    constructor
    · intro h
      apply hfMem_ext
      intro z
      constructor
      · intro hzt
        have hzp : hfMem z p := hp t.1 z ((hfMem_iff t.1 p).mpr t.2) hzt
        exact absurd hzt (h ⟨z, hzp⟩)
      · intro hz0
        exact absurd hz0 (not_hfMem_zero z)
    · intro ht a hat
      change hfMem a.1 t.1 at hat
      rw [ht] at hat
      exact not_hfMem_zero a.1 hat
  | x :: vs, t => by
    rw [relIsTuple_cons, List.map_cons, hfTupleList_cons]
    constructor
    · rintro ⟨q, hq, hvs⟩
      rw [relIsOPair_hfs_iff hp] at hq
      rw [relIsTuple_hfs_iff hp] at hvs
      rw [hq, hvs]
    · intro ht
      have htp : hfMem t.1 p := (hfMem_iff t.1 p).mpr t.2
      have hpair_mem : hfMem (hfPair x.1 (hfTupleList (vs.map Subtype.val))) p := by
        apply hp t.1 _ htp
        rw [ht, hfMem_oPair_iff]
        exact Or.inr rfl
      have hq_mem : hfMem (hfTupleList (vs.map Subtype.val)) p := by
        apply hp _ _ hpair_mem
        rw [hfMem_pair_iff]
        exact Or.inr rfl
      refine ⟨⟨hfTupleList (vs.map Subtype.val), hq_mem⟩, ?_, ?_⟩
      · rw [relIsOPair_hfs_iff hp, ht]
      · rw [relIsTuple_hfs_iff hp]

private lemma relIsTupleIn_hfs_iff {p : ℕ} (hp : hfTrans p)
    (vs : List {z : ℕ // p.testBit z = true}) (r : {z : ℕ // p.testBit z = true}) :
    RelIsTupleIn (fun a b : {z : ℕ // p.testBit z = true} => hfMem a.1 b.1) vs r ↔
      hfMem (hfTupleList (vs.map Subtype.val)) r.1 := by
  rw [relIsTupleIn_iff]
  constructor
  · rintro ⟨t, ht, htr⟩
    rw [relIsTuple_hfs_iff hp] at ht
    rwa [← ht]
  · intro hr
    have hrp : hfMem r.1 p := (hfMem_iff r.1 p).mpr r.2
    have htp : hfMem (hfTupleList (vs.map Subtype.val)) p := hp r.1 _ hrp hr
    refine ⟨⟨hfTupleList (vs.map Subtype.val), htp⟩, ?_, hr⟩
    rw [relIsTuple_hfs_iff hp]

private def findPreimage {X : Type u} {Y : Type _} (i : X → Y) [DecidableEq Y]
    (x₀ : X) (y : Y) : List X → X
  | [] => x₀
  | x :: xs => if i x = y then x else findPreimage i x₀ y xs

private lemma findPreimage_spec {X : Type u} {Y : Type _} (i : X → Y) [DecidableEq Y]
    (hi : Function.Injective i) (x₀ : X) :
    ∀ {l : List X} {x : X}, x ∈ l → findPreimage i x₀ (i x) l = x
  | [], _, hx => nomatch hx
  | a :: xs, x, hx => by
    simp only [findPreimage]
    split_ifs with h
    · exact hi h
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl h
      · exact findPreimage_spec i hi x₀ hxs

/-- Constructive realization of a decidable `n`-ary relation `R` on an inhabited finite discrete
type `X` inside a finite Ackermann-coded membership structure. -/
def reln_hfs {X : Type u} {n : ℕ} (hfin : ListFinite X) [DecidableEq X] (x₀ : X)
    (R : (Fin n → X) → Prop) (hdecR : DecidablePred R) : RelnHFSResult R :=
  let ke := finite_discrete_equiv_fin hfin
  let k := ke.1
  let e : X ≃ Fin k := ke.2
  have hk_pos : 0 < k := Fin.pos (e x₀)
  let d₀ : ℕ := hfVN k
  let p : ℕ := hfPowersetIter (2 * n + 1) d₀
  have hd₀_trans : hfTrans d₀ := hfTrans_vn k
  have hp_trans : hfTrans p := hfTrans_powersetIter hd₀_trans (2 * n + 1)
  have hd₀_mem_p : hfMem d₀ p := by
    have hd1 : hfMem d₀ (hfPowersetIter 1 d₀) := by
      rw [hfPowersetIter_succ, hfPowersetIter_zero]
      exact hfMem_self_powerset d₀
    exact hfMem_powersetIter_of_le hd₀_trans (by omega) hd1
  let encodeTuple : (Fin n → X) → ℕ := fun v => hfTuple (fun j => hfVN (e (v j)).1)
  let hfinFun := hfin.finFun n
  let r₀ : ℕ :=
    hfinFun.elems.foldl
      (fun acc v => if @decide (R v) (hdecR v) then acc ||| 2 ^ encodeTuple v else acc) 0
  have hr₀_mem_pow : ∀ z, hfMem z r₀ → hfMem z (hfPowersetIter (2 * n) d₀) := by
    intro z hz
    rw [hfMem_iff] at hz
    have hfold := testBit_foldl_or_two_pow encodeTuple (fun v => @decide (R v) (hdecR v))
      hfinFun.elems 0 z
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hfold
    obtain ⟨v, _, _, rfl⟩ := hfold.mp hz
    apply hfMem_tuple_powersetIter hd₀_trans (hfMem_zero_vn hk_pos)
    intro j
    exact (hfMem_vn_iff (hfVN (e (v j)).1) k).mpr ⟨(e (v j)).1, (e (v j)).2, rfl⟩
  have hr₀_mem_p : hfMem r₀ p := by
    change hfMem r₀ (hfPowersetIter (2 * n + 1) d₀)
    rw [hfPowersetIter_succ, hfMem_powerset_iff]
    exact hr₀_mem_pow
  let Y := {z : ℕ // p.testBit z = true}
  let hfinY : ListFinite Y :=
    { elems :=
        (List.range p).filterMap fun z =>
          if h : p.testBit z = true then some ⟨z, h⟩ else none
      complete := fun ⟨z, hz⟩ => by
        simp only [List.mem_filterMap, List.mem_range]
        exact ⟨z, lt_of_hfMem ((hfMem_iff z p).mpr hz), by simp [hz]⟩ }
  let i : X → Y := fun x =>
    ⟨hfVN (e x).1, by
      have hx_d : hfMem (hfVN (e x).1) d₀ :=
        (hfMem_vn_iff (hfVN (e x).1) k).mpr ⟨(e x).1, (e x).2, rfl⟩
      exact (hfMem_iff _ p).mp (hp_trans d₀ _ hd₀_mem_p hx_d)⟩
  have hi_inj : Function.Injective i := by
    intro x₁ x₂ hx
    have hval : hfVN (e x₁).1 = hfVN (e x₂).1 := congrArg Subtype.val hx
    exact e.injective (Fin.ext (hfVN_inj hval))
  let s : Y → X := fun y => findPreimage i x₀ y hfin.elems
  { Y := Y
    hfinY := hfinY
    hdecY := inferInstance
    memB := fun a b => b.1.testBit a.1
    d := ⟨d₀, (hfMem_iff d₀ p).mp hd₀_mem_p⟩
    r := ⟨r₀, (hfMem_iff r₀ p).mp hr₀_mem_p⟩
    i := i
    s := s
    mem_i_d := fun x => (hfMem_vn_iff (hfVN (e x).1) k).mpr ⟨(e x).1, (e x).2, rfl⟩
    exists_of_mem_d := fun y hy => by
      obtain ⟨j, hj, hyj⟩ := (hfMem_vn_iff y.1 k).mp hy
      exact ⟨e.symm ⟨j, hj⟩, Subtype.ext (by simp [i, hyj])⟩
    s_i := fun x => findPreimage_spec i hi_inj x₀ (hfin.complete x)
    rel_iff_tupleIn := fun v => by
      change R v ↔ RelIsTupleIn (fun a b : Y => hfMem a.1 b.1) _ _
      rw [relIsTupleIn_hfs_iff hp_trans]
      rw [finToList_map Subtype.val (fun j => i (v j))]
      rw [← hfTuple_eq_hfTupleList]
      have hfold := testBit_foldl_or_two_pow encodeTuple (fun w => @decide (R w) (hdecR w))
        hfinFun.elems 0 (encodeTuple v)
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hfold
      rw [hfMem_iff]
      change R v ↔ r₀.testBit (encodeTuple v) = true
      rw [hfold]
      constructor
      · intro hv
        refine ⟨v, hfinFun.complete v, ?_, rfl⟩
        have := hdecR v
        simp [hv]
      · rintro ⟨w, _, hRw, hweq⟩
        have hwv : w = v := by
          have hvn : (fun j => hfVN (e (w j)).1) = (fun j => hfVN (e (v j)).1) :=
            hfTuple_inj hweq
          funext j
          exact e.injective (Fin.ext (hfVN_inj (congrFun hvn j)))
        subst hwv
        have := hdecR w
        simpa using hRw }

/-! ### Reduction from `relSig n` to `binarySig` -/

/-- Extract the variable index of a first-order term (returning `0` on function applications). -/
def relTermVar {S : FOSig.{u, v}} : FOTerm S → ℕ
  | .var x => x
  | .func _ _ => 0

/-- Evaluation of a `relSig n` term equals evaluation at `relTermVar`. -/
@[simp]
theorem eval_relTermVar {n : ℕ} {D : Type w} (M : FOModel (relSig n) D) (ρ : ℕ → D) :
    ∀ t : FOTerm (relSig n), t.eval M ρ = ρ (relTermVar t)
  | .var _ => by rfl
  | .func f _ => Empty.elim f

/-- Variables of a `relSig n` term form the singleton `[relTermVar t]`. -/
@[simp]
theorem vars_relTermVar {n : ℕ} : ∀ t : FOTerm (relSig n), t.vars = [relTermVar t]
  | .var _ => by rfl
  | .func f _ => Empty.elim f

/-- Signature-generic encoding of relational formulas into `binarySig`. -/
private def compressEncodeGen {S : FOSig.{u, v}} (dVar rVar : ℕ) : FOForm S → FOForm binarySig
  | .bot => .bot
  | .atom P ts =>
    let vs : List ℕ :=
      (List.finRange (S.arPreds P)).map fun j => relTermVar (ts j)
    mbIsTupleIn vs rVar
  | .bin op φ ψ => .bin op (compressEncodeGen dVar rVar φ) (compressEncodeGen dVar rVar ψ)
  | .quant .all φ =>
    .all (.imp (memAtom 0 (dVar + 1)) (compressEncodeGen (dVar + 1) (rVar + 1) φ))
  | .quant .ex φ =>
    .ex (.conj (memAtom 0 (dVar + 1)) (compressEncodeGen (dVar + 1) (rVar + 1) φ))

/-- Recursive encoding of a `relSig n` formula into `binarySig` relative to domain variable `dVar`
and relation variable `rVar`. -/
def compressEncodeAux {n : ℕ} (dVar rVar : ℕ) : FOForm (relSig n) → FOForm binarySig :=
  compressEncodeGen dVar rVar

/-- Full compression of a `relSig n` formula into `binarySig`, asserting nonemptiness of the
domain variable and membership of all free variables of `φ`. -/
def compressEncode {n : ℕ} (φ : FOForm (relSig n)) : FOForm binarySig :=
  let d := φ.maxFreeVar
  let r := φ.maxFreeVar + 1
  let phi1 := FOForm.ex (memAtom 0 (d + 1))
  let phi2 := FOForm.bigConj (φ.freeVars.map fun x => memAtom x d)
  FOForm.conj phi1 (FOForm.conj phi2 (compressEncodeAux d r φ))

/-- Definitional equation for `compressEncode`. -/
theorem compressEncode_def {n : ℕ} (φ : FOForm (relSig n)) :
    compressEncode φ =
      FOForm.conj (FOForm.ex (memAtom 0 (φ.maxFreeVar + 1)))
        (FOForm.conj (FOForm.bigConj (φ.freeVars.map fun x => memAtom x φ.maxFreeVar))
          (compressEncodeAux φ.maxFreeVar (φ.maxFreeVar + 1) φ)) := by rfl

private lemma finRange_map_eq_finToList {α : Type _} :
    ∀ {n : ℕ} (f : Fin n → α), (List.finRange n).map f = finToList f
  | 0, _ => by simp [finToList]
  | _ + 1, f => by
    simp [List.finRange_succ, finToList, Function.comp_def, finRange_map_eq_finToList]

private lemma sat_relSig_atom {n : ℕ} {D : Type w} (M : FOModel (relSig n) D)
    (P : (relSig n).Preds) (ts : Fin ((relSig n).arPreds P) → FOTerm (relSig n))
    (ρ : ℕ → D) (u : (Fin n → D) → Prop)
    (hu : ∀ v : Fin n → D, v ∈ M.evalPred () ↔ u v) :
    (FOForm.atom P ts).Sat M ρ ↔
      u (fun j : Fin n => (ts (j.cast (by cases P; rfl))).eval M ρ) := by
  rw [FOForm.sat_atom]
  cases P
  exact hu _

private lemma quant_freeVars_lt {S : FOSig.{u, v}} {q : Quant} {φ : FOForm S} {dVar : ℕ}
    (hfree : ∀ x ∈ (FOForm.quant q φ).freeVars, x < dVar) :
    ∀ v ∈ φ.freeVars, v < dVar + 1 := by
  intro v hv
  cases v with
  | zero => omega
  | succ m => exact Nat.succ_lt_succ (hfree m (FOForm.mem_freeVars_quant_iff.mpr hv))

private lemma quant_agree_ext {S : FOSig.{u, v}} {α : Type _} {β : Type _} (f : α → β)
    {q : Quant} {φ : FOForm S} {ρ₁ : ℕ → α} {ρ₂ : ℕ → β}
    (hagree : ∀ x ∈ (FOForm.quant q φ).freeVars, f (ρ₁ x) = ρ₂ x)
    (a : α) (b : β) (hab : f a = b) :
    ∀ v ∈ φ.freeVars, f (deBruijnExt a ρ₁ v) = deBruijnExt b ρ₂ v := by
  intro v hv
  cases v with
  | zero => exact hab
  | succ m => exact hagree m (FOForm.mem_freeVars_quant_iff.mpr hv)

private lemma sat_compressEncodeAux_sound {n : ℕ}
    {X : Type} {M : FOModel (relSig n) X} (res : RelnHFSResult (fun v => v ∈ M.evalPred ()))
    (M' : FOModel binarySig res.Y)
    (hmem : ∀ a b : res.Y, evalMem M' a b ↔ res.mem a b) :
    ∀ (φ : FOForm (relSig n)) (dVar rVar : ℕ) (ρX : ℕ → X) (ρY : ℕ → res.Y),
      dVar < rVar →
      (∀ x ∈ φ.freeVars, x < dVar) →
      ρY dVar = res.d →
      ρY rVar = res.r →
      (∀ x ∈ φ.freeVars, ρY x = res.i (ρX x)) →
      (φ.Sat M ρX ↔ (compressEncodeAux dVar rVar φ).Sat M' ρY)
  | .bot, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .atom P ts, dVar, rVar, ρX, ρY, _, _, _, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, sat_mbIsTupleIn]
    rw [sat_relSig_atom M P ts ρX _ (fun v => res.rel_iff_tupleIn v)]
    have hlist :
        ((List.finRange ((relSig n).arPreds P)).map fun j => relTermVar (ts j)).map ρY =
          finToList (fun j : Fin n => res.i ((ts (j.cast (by cases P; rfl))).eval M ρX)) := by
      have hcast :
          (List.finRange ((relSig n).arPreds P)).map (fun j => relTermVar (ts j)) =
            (List.finRange n).map
              (fun j : Fin n => relTermVar (ts (j.cast (by cases P; rfl)))) := by
        cases P; rfl
      rw [hcast, finRange_map_eq_finToList, finToList_map]
      congr 1
      funext j
      rw [eval_relTermVar]
      apply hagree (relTermVar (ts (j.cast (by cases P; rfl))))
      rw [FOForm.mem_freeVars_atom_iff]
      exact ⟨j.cast (by cases P; rfl), by simp⟩
    have hrel_equiv : ∀ (vs : List res.Y) (r : res.Y),
        RelIsTupleIn res.mem vs r ↔ RelIsTupleIn (evalMem M') vs r := by
      have hpair : ∀ a b c : res.Y,
          RelIsPair res.mem a b c ↔ RelIsPair (evalMem M') a b c := by
        intro a b c
        simp only [RelIsPair, RelExtEq, hmem]
      have hop : ∀ a b c : res.Y,
          RelIsOPair res.mem a b c ↔ RelIsOPair (evalMem M') a b c := by
        intro a b c
        simp only [RelIsOPair, hpair]
      have htup : ∀ (vs : List res.Y) (t : res.Y),
          RelIsTuple res.mem t vs ↔ RelIsTuple (evalMem M') t vs := by
        intro vs
        induction vs with
        | nil => intro t; simp [RelIsTuple, hmem]
        | cons x xs ih =>
          intro t
          simp only [RelIsTuple, hop, ih]
      intro vs r
      simp only [RelIsTupleIn, htup, hmem]
    rw [hlist, hr]
    exact hrel_equiv _ _
  | .bin op φ ψ, dVar, rVar, ρX, ρY, hdr, hfree, hd, hr, hagree => by
    have hφ := sat_compressEncodeAux_sound res M' hmem φ dVar rVar ρX ρY hdr
      (fun x hx => hfree x (by simp [hx])) hd hr (fun x hx => hagree x (by simp [hx]))
    have hψ := sat_compressEncodeAux_sound res M' hmem ψ dVar rVar ρX ρY hdr
      (fun x hx => hfree x (by simp [hx])) hd hr (fun x hx => hagree x (by simp [hx]))
    cases op <;> simp [compressEncodeAux, compressEncodeGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant .all φ, dVar, rVar, ρX, ρY, hdr, hfree, hd, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, FOForm.sat_all, FOForm.sat_imp, sat_memAtom,
      deBruijnExt_succ, hd]
    have hstep : ∀ x : X, φ.Sat M (deBruijnExt x ρX) ↔
        (compressEncodeAux (dVar + 1) (rVar + 1) φ).Sat M' (deBruijnExt (res.i x) ρY) :=
      fun x => sat_compressEncodeAux_sound res M' hmem φ (dVar + 1) (rVar + 1)
        (deBruijnExt x ρX) (deBruijnExt (res.i x) ρY) (by omega)
        (quant_freeVars_lt hfree) (by simp [hd]) (by simp [hr])
        (fun v hv => (quant_agree_ext res.i (fun u hu => (hagree u hu).symm)
          x (res.i x) rfl v hv).symm)
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := res.exists_of_mem_d y ((hmem y res.d).mp hy)
      exact (hstep x).mp (h x)
    · intro h x
      exact (hstep x).mpr (h (res.i x) ((hmem (res.i x) res.d).mpr (res.mem_i_d x)))
  | .quant .ex φ, dVar, rVar, ρX, ρY, hdr, hfree, hd, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, FOForm.sat_ex, FOForm.sat_conj, sat_memAtom,
      deBruijnExt_succ, hd]
    have hstep : ∀ x : X, φ.Sat M (deBruijnExt x ρX) ↔
        (compressEncodeAux (dVar + 1) (rVar + 1) φ).Sat M' (deBruijnExt (res.i x) ρY) :=
      fun x => sat_compressEncodeAux_sound res M' hmem φ (dVar + 1) (rVar + 1)
        (deBruijnExt x ρX) (deBruijnExt (res.i x) ρY) (by omega)
        (quant_freeVars_lt hfree) (by simp [hd]) (by simp [hr])
        (fun v hv => (quant_agree_ext res.i (fun u hu => (hagree u hu).symm)
          x (res.i x) rfl v hv).symm)
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨res.i x, (hmem (res.i x) res.d).mpr (res.mem_i_d x), (hstep x).mp hx⟩
    · rintro ⟨y, hy, hsat⟩
      obtain ⟨x, rfl⟩ := res.exists_of_mem_d y ((hmem y res.d).mp hy)
      exact ⟨x, (hstep x).mpr hsat⟩

/-- Soundness of `compressEncode` onto discrete finite models over `binarySig`. -/
theorem compressEncode_sound' {n : ℕ} {φ : FOForm (relSig n)} :
    FSAT' (relSig n) φ → FSAT' binarySig (compressEncode φ) := by
  rintro ⟨X, hdecX, M, hfinX, hdecM, ρ, hsat⟩
  let res := reln_hfs hfinX (ρ 0) (fun v => v ∈ M.evalPred ()) (hdecM ())
  let M' : FOModel binarySig res.Y :=
    { evalFunc := fun f => Empty.elim f
      evalPred := fun P =>
        {v | res.mem (v (Fin.cast (by cases P; rfl) ⟨0, by decide⟩))
          (v (Fin.cast (by cases P; rfl) ⟨1, by decide⟩))} }
  have hdecM' : FOModelDecidable M' := fun _ v => res.hdecMem _ _
  have hmem : ∀ a b : res.Y, evalMem M' a b ↔ res.mem a b := by
    intro a b
    rw [evalMem_iff_evalPred]
    rfl
  let d := φ.maxFreeVar
  let r := φ.maxFreeVar + 1
  let ρ' : ℕ → res.Y := fun k =>
    if k = d then res.d else if k = r then res.r else res.i (ρ k)
  refine ⟨res.Y, res.hdecY, M', res.hfinY, hdecM', ρ', ?_⟩
  rw [compressEncode_def]
  simp only [FOForm.sat_conj, FOForm.sat_ex, sat_memAtom, deBruijnExt_zero, deBruijnExt_succ,
    FOForm.sat_bigConj, List.mem_map]
  refine ⟨⟨res.i (ρ 0), ?_⟩, ?_, ?_⟩
  · have hd_eq : ρ' d = res.d := by simp [ρ']
    rw [hd_eq, hmem]
    exact res.mem_i_d (ρ 0)
  · rintro ψ ⟨x, hx, rfl⟩
    simp only [sat_memAtom]
    have hlt : x < d := FOForm.lt_maxFreeVar hx
    have hρx : ρ' x = res.i (ρ x) := by
      have hne1 : x ≠ d := Nat.ne_of_lt hlt
      have hne2 : x ≠ r := by omega
      simp [ρ', hne1, hne2]
    have hd_eq : ρ' d = res.d := by simp [ρ']
    rw [hρx, hd_eq, hmem]
    exact res.mem_i_d (ρ x)
  · have hd_eq : ρ' d = res.d := by simp [ρ']
    have hr_eq : ρ' r = res.r := by
      have hne : r ≠ d := by omega
      simp [ρ', hne]
    have hagree : ∀ x ∈ φ.freeVars, ρ' x = res.i (ρ x) := by
      intro x hx
      have hlt : x < d := FOForm.lt_maxFreeVar hx
      have hne1 : x ≠ d := Nat.ne_of_lt hlt
      have hne2 : x ≠ r := by omega
      simp [ρ', hne1, hne2]
    exact (sat_compressEncodeAux_sound res M' hmem φ d r ρ ρ' (by omega)
      (fun x hx => FOForm.lt_maxFreeVar hx) hd_eq hr_eq hagree).mp hsat

/-- Soundness of `compressEncode` into finite models over `binarySig`. -/
theorem compressEncode_sound {n : ℕ} {φ : FOForm (relSig n)} :
    FSAT' (relSig n) φ → FSAT binarySig (compressEncode φ) := by
  intro h
  obtain ⟨Y, _, M, hfin, hdec, ρ, hsat⟩ := compressEncode_sound' h
  exact ⟨Y, M, hfin, hdec, ρ, hsat⟩

private lemma sat_compressEncodeAux_complete {n : ℕ}
    {Y : Type} (M : FOModel binarySig Y) (dEl rEl : Y)
    (memB : Y → Bool) (hmemB : ∀ y, memB y = true ↔ evalMem M y dEl)
    (M' : FOModel (relSig n) {y : Y // memB y = true})
    (hM' : ∀ v : Fin n → {y : Y // memB y = true},
      v ∈ M'.evalPred () ↔ RelIsTupleIn (evalMem M) (finToList (fun j => (v j).1)) rEl) :
    ∀ (φ : FOForm (relSig n)) (dVar rVar : ℕ)
      (ρY : ℕ → Y) (ρD : ℕ → {y : Y // memB y = true}),
      dVar < rVar →
      (∀ x ∈ φ.freeVars, x < dVar) →
      ρY dVar = dEl →
      ρY rVar = rEl →
      (∀ x ∈ φ.freeVars, (ρD x).1 = ρY x) →
      (φ.Sat M' ρD ↔ (compressEncodeAux dVar rVar φ).Sat M ρY)
  | .bot, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .atom P ts, dVar, rVar, ρY, ρD, _, _, _, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, sat_mbIsTupleIn]
    rw [sat_relSig_atom M' P ts ρD _ hM']
    have hlist :
        ((List.finRange ((relSig n).arPreds P)).map fun j => relTermVar (ts j)).map ρY =
          finToList (fun j : Fin n => ((ts (j.cast (by cases P; rfl))).eval M' ρD).1) := by
      have hcast :
          (List.finRange ((relSig n).arPreds P)).map (fun j => relTermVar (ts j)) =
            (List.finRange n).map
              (fun j : Fin n => relTermVar (ts (j.cast (by cases P; rfl)))) := by
        cases P; rfl
      rw [hcast, finRange_map_eq_finToList, finToList_map]
      congr 1
      funext j
      rw [eval_relTermVar]
      symm
      apply hagree (relTermVar (ts (j.cast (by cases P; rfl))))
      rw [FOForm.mem_freeVars_atom_iff]
      exact ⟨j.cast (by cases P; rfl), by simp⟩
    rw [hlist, hr]
  | .bin op φ ψ, dVar, rVar, ρY, ρD, hdr, hfree, hd, hr, hagree => by
    have hφ := sat_compressEncodeAux_complete M dEl rEl memB hmemB M' hM' φ dVar rVar ρY ρD hdr
      (fun x hx => hfree x (by simp [hx])) hd hr (fun x hx => hagree x (by simp [hx]))
    have hψ := sat_compressEncodeAux_complete M dEl rEl memB hmemB M' hM' ψ dVar rVar ρY ρD hdr
      (fun x hx => hfree x (by simp [hx])) hd hr (fun x hx => hagree x (by simp [hx]))
    cases op <;> simp [compressEncodeAux, compressEncodeGen, FOForm.Sat, BinOp.eval, hφ, hψ]
  | .quant .all φ, dVar, rVar, ρY, ρD, hdr, hfree, hd, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, FOForm.sat_all, FOForm.sat_imp, sat_memAtom,
      deBruijnExt_succ, hd]
    have hstep : ∀ a : {y : Y // memB y = true}, φ.Sat M' (deBruijnExt a ρD) ↔
        (compressEncodeAux (dVar + 1) (rVar + 1) φ).Sat M (deBruijnExt a.1 ρY) :=
      fun a => sat_compressEncodeAux_complete M dEl rEl memB hmemB M' hM'
        φ (dVar + 1) (rVar + 1) (deBruijnExt a.1 ρY) (deBruijnExt a ρD) (by omega)
        (quant_freeVars_lt hfree) (by simp [hd]) (by simp [hr])
        (quant_agree_ext Subtype.val hagree a a.1 rfl)
    constructor
    · intro h y hy
      exact (hstep ⟨y, (hmemB y).mpr hy⟩).mp (h ⟨y, (hmemB y).mpr hy⟩)
    · intro h a
      exact (hstep a).mpr (h a.1 ((hmemB a.1).mp a.2))
  | .quant .ex φ, dVar, rVar, ρY, ρD, hdr, hfree, hd, hr, hagree => by
    simp only [compressEncodeAux, compressEncodeGen, FOForm.sat_ex, FOForm.sat_conj, sat_memAtom,
      deBruijnExt_succ, hd]
    have hstep : ∀ a : {y : Y // memB y = true}, φ.Sat M' (deBruijnExt a ρD) ↔
        (compressEncodeAux (dVar + 1) (rVar + 1) φ).Sat M (deBruijnExt a.1 ρY) :=
      fun a => sat_compressEncodeAux_complete M dEl rEl memB hmemB M' hM'
        φ (dVar + 1) (rVar + 1) (deBruijnExt a.1 ρY) (deBruijnExt a ρD) (by omega)
        (quant_freeVars_lt hfree) (by simp [hd]) (by simp [hr])
        (quant_agree_ext Subtype.val hagree a a.1 rfl)
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.1, (hmemB a.1).mp a.2, (hstep a).mp ha⟩
    · rintro ⟨y, hy, hsat⟩
      exact ⟨⟨y, (hmemB y).mpr hy⟩, (hstep ⟨y, (hmemB y).mpr hy⟩).mpr hsat⟩

private lemma compressEncode_complete_aux {n : ℕ} {φ : FOForm (relSig n)}
    {Y : Type} (M : FOModel binarySig Y) (hfinY : ListFinite Y) (hdecM : FOModelDecidable M)
    (ρ : ℕ → Y) (hsat : (compressEncode φ).Sat M ρ) :
    ∃ (D : Type) (M' : FOModel (relSig n) D) (_ : ListFinite D) (_ : FOModelDecidable M')
      (ρ' : ℕ → D), (D = {y : Y // @decide (evalMem M y (ρ φ.maxFreeVar))
        (FOForm.decidableSat M hfinY hdecM (memAtom 0 1)
          (deBruijnExt y fun _ => ρ φ.maxFreeVar)) = true}) ∧ φ.Sat M' ρ' := by
  let d := φ.maxFreeVar
  let r := φ.maxFreeVar + 1
  rw [compressEncode_def] at hsat
  simp only [FOForm.sat_conj, FOForm.sat_ex, sat_memAtom, deBruijnExt_zero, deBruijnExt_succ,
    FOForm.sat_bigConj, List.mem_map] at hsat
  obtain ⟨⟨z, hz⟩, hfv, haux⟩ := hsat
  let decMem : ∀ a b : Y, Decidable (evalMem M a b) := fun a b =>
    FOForm.decidableSat M hfinY hdecM (memAtom 0 1) (deBruijnExt a fun _ => b)
  let memB : Y → Bool := fun y => @decide (evalMem M y (ρ d)) (decMem y (ρ d))
  have hmemB : ∀ y, memB y = true ↔ evalMem M y (ρ d) := by
    intro y
    have := decMem y (ρ d)
    simp [memB]
  let D := {y : Y // memB y = true}
  have hfinD : ListFinite D := hfinY.subtypeBool memB
  let y₀ : D := ⟨z, (hmemB z).mpr hz⟩
  let M' : FOModel (relSig n) D :=
    { evalFunc := fun f => Empty.elim f
      evalPred := fun _ =>
        {v | RelIsTupleIn (evalMem M) (finToList (fun j => (v j).1)) (ρ r)} }
  have hdecM' : FOModelDecidable M' := fun _ v =>
    decidableRelIsTupleIn hfinY decMem (finToList (fun j => (v j).1)) (ρ r)
  let ρ' : ℕ → D := fun k =>
    if h : memB (ρ k) = true then ⟨ρ k, h⟩ else y₀
  have hagree : ∀ x ∈ φ.freeVars, (ρ' x).1 = ρ x := by
    intro x hx
    have hmemx : evalMem M (ρ x) (ρ d) := by
      have hsatx := hfv (memAtom x d) ⟨x, hx, rfl⟩
      simpa [sat_memAtom] using hsatx
    have hbx : memB (ρ x) = true := (hmemB (ρ x)).mpr hmemx
    simp [ρ', hbx]
  have hsat' : φ.Sat M' ρ' :=
    (sat_compressEncodeAux_complete M (ρ d) (ρ r) memB hmemB M' (fun _ => Iff.rfl)
      φ d r ρ ρ' (by omega) (fun x hx => FOForm.lt_maxFreeVar hx) rfl rfl hagree).mpr haux
  exact ⟨D, M', hfinD, hdecM', ρ', rfl, hsat'⟩

/-- Completeness of `compressEncode` for finite satisfiability `FSAT`. -/
theorem compressEncode_complete_fsat {n : ℕ} {φ : FOForm (relSig n)} :
    FSAT binarySig (compressEncode φ) → FSAT (relSig n) φ := by
  rintro ⟨Y, M, hfinY, hdecM, ρ, hsat⟩
  obtain ⟨D, M', hfinD, hdecM', ρ', _, hsat'⟩ :=
    compressEncode_complete_aux M hfinY hdecM ρ hsat
  exact ⟨D, M', hfinD, hdecM', ρ', hsat'⟩

/-- Completeness of `compressEncode` for discrete finite satisfiability `FSAT'`. -/
theorem compressEncode_complete_fsat' {n : ℕ} {φ : FOForm (relSig n)} :
    FSAT' binarySig (compressEncode φ) → FSAT' (relSig n) φ := by
  rintro ⟨Y, hdecY, M, hfinY, hdecM, ρ, hsat⟩
  obtain ⟨D, M', hfinD, hdecM', ρ', hDeq, hsat'⟩ :=
    compressEncode_complete_aux M hfinY hdecM ρ hsat
  have hdecD : DecidableEq D := by
    rw [hDeq]
    exact inferInstance
  exact ⟨D, hdecD, M', hfinD, hdecM', ρ', hsat'⟩

/-- Many-one reduction from `FSAT' (relSig n)` to `FSAT' binarySig`. -/
def compress_relations_fsat'_to_fsat' (n : ℕ) :
    ManyOneRed (FSAT' (relSig n)) (FSAT' binarySig) where
  toFun := compressEncode
  spec _ := ⟨compressEncode_sound', compressEncode_complete_fsat'⟩

end Papers.arxiv_2104_14445
