module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Lanski Strictly-Increasing Word Algebra and Triangular Matrix Ring

This module constructs the algebraic building blocks for the counterexamples in
`Papers.arxiv_2109_14043.Counterexamples` under standard Lean axioms:

1. `BWord`: nonempty strictly increasing words of natural numbers, with concatenation `BWord.append`
   and standard increasing words `BWord.incWord`.
2. `LanskiAlg`: the Lanski strictly-increasing word algebra over `ZMod 2`, with nilpotency and
   annihilator characterizations.
3. `LanskiRing`: the unitization `R_A = ZMod 2 × LanskiAlg` of `LanskiAlg`.
4. `TriRing`: the triangular matrix ring `T = [[R_A, R_A], [A, R_A]]`.
-/

public section

namespace Papers.arxiv_2109_14043

/-! ### Part 1: Strictly Increasing Words (`BWord`) -/

/-- A nonempty strictly increasing word of natural numbers. -/
@[ext]
structure BWord where
  /-- Underlying strictly increasing nonempty list of natural numbers. -/
  toList : List ℕ
  ne_nil : toList ≠ []
  sorted : toList.Pairwise (· < ·)
deriving DecidableEq

/-- The first entry of a strictly increasing word `u`. -/
def BWord.head (u : BWord) : ℕ :=
  u.toList.head u.ne_nil

/-- The last entry of a strictly increasing word `u`. -/
def BWord.last (u : BWord) : ℕ :=
  u.toList.getLast u.ne_nil

/-- The length of a strictly increasing word `u`. -/
def BWord.len (u : BWord) : ℕ :=
  u.toList.length

theorem BWord.head_mem (u : BWord) : u.head ∈ u.toList := by
  exact List.head_mem u.ne_nil

theorem BWord.last_mem (u : BWord) : u.last ∈ u.toList := by
  exact List.getLast_mem u.ne_nil

theorem BWord.len_pos (u : BWord) : 0 < u.len := by
  exact List.length_pos_of_ne_nil u.ne_nil

private theorem list_head_le_of_pairwise :
    ∀ {xs : List ℕ} (hne : xs ≠ []), xs.Pairwise (· < ·) → ∀ x ∈ xs, xs.head hne ≤ x
  | [], hne, _, _, _ => (hne rfl).elim
  | _ :: xs, _, h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp h).1 x hxs)

private theorem list_le_getLast_of_pairwise :
    ∀ {xs : List ℕ} (hne : xs ≠ []), xs.Pairwise (· < ·) → ∀ x ∈ xs, x ≤ xs.getLast hne
  | [], hne, _, _, _ => (hne rfl).elim
  | [a], _, _, x, hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact le_rfl
  | a :: b :: xs, _, h, x, hx => by
      have h2 : (b :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
      have hlast : (a :: b :: xs).getLast (List.cons_ne_nil _ _) =
          (b :: xs).getLast (List.cons_ne_nil _ _) := rfl
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hxs
      · have hxb : x < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
        have hbl : b ≤ (b :: xs).getLast (List.cons_ne_nil _ _) :=
          list_le_getLast_of_pairwise (List.cons_ne_nil _ _) h2 b List.mem_cons_self
        exact le_of_lt (lt_of_lt_of_le hxb hbl)
      · exact list_le_getLast_of_pairwise (List.cons_ne_nil _ _) h2 x hxs

private theorem list_head_add_length_le_getLast :
    ∀ {xs : List ℕ} (hne : xs ≠ []), xs.Pairwise (· < ·) →
      xs.head hne + xs.length ≤ xs.getLast hne + 1
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => by simp
  | a :: b :: xs, _, h => by
      have h2 : (b :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
      have hab : a < b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
      have ih := list_head_add_length_le_getLast (List.cons_ne_nil _ _) h2
      have hlast : (a :: b :: xs).getLast (List.cons_ne_nil _ _) =
          (b :: xs).getLast (List.cons_ne_nil _ _) := rfl
      have hhead : (a :: b :: xs).head (List.cons_ne_nil _ _) = a := rfl
      have hhead2 : (b :: xs).head (List.cons_ne_nil _ _) = b := rfl
      rw [hhead, hlast]
      rw [hhead2] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem BWord.head_le_of_mem {u : BWord} {x : ℕ} (hx : x ∈ u.toList) :
    u.head ≤ x := by
  exact list_head_le_of_pairwise u.ne_nil u.sorted x hx

theorem BWord.le_last_of_mem {u : BWord} {x : ℕ} (hx : x ∈ u.toList) :
    x ≤ u.last := by
  exact list_le_getLast_of_pairwise u.ne_nil u.sorted x hx

theorem BWord.head_le_last (u : BWord) :
    u.head ≤ u.last := by
  exact u.le_last_of_mem u.head_mem

theorem BWord.len_le_last_add_one (u : BWord) :
    u.len ≤ u.last + 1 := by
  have h := list_head_add_length_le_getLast u.ne_nil u.sorted
  exact le_trans (Nat.le_add_left _ _) h

/-- A singleton word `[n]`. -/
def BWord.single (n : ℕ) : BWord where
  toList := [n]
  ne_nil := List.cons_ne_nil _ _
  sorted := List.pairwise_singleton _ _

@[simp]
theorem BWord.single_toList (n : ℕ) : (BWord.single n).toList = [n] := by
  rfl

@[simp]
theorem BWord.single_head (n : ℕ) : (BWord.single n).head = n := by
  rfl

@[simp]
theorem BWord.single_last (n : ℕ) : (BWord.single n).last = n := by
  rfl

@[simp]
theorem BWord.single_len (n : ℕ) : (BWord.single n).len = 1 := by
  rfl

/-- Concatenation of two strictly increasing words `u, v` when `u.last < v.head`. -/
def BWord.append (u v : BWord) (h : u.last < v.head) : BWord where
  toList := u.toList ++ v.toList
  ne_nil := List.append_ne_nil_of_left_ne_nil u.ne_nil v.toList
  sorted := List.pairwise_append.mpr
    ⟨u.sorted, v.sorted, fun _ ha _ hb ↦
      lt_of_le_of_lt (u.le_last_of_mem ha) (lt_of_lt_of_le h (v.head_le_of_mem hb))⟩

@[simp]
theorem BWord.append_toList (u v : BWord) (h : u.last < v.head) :
    (u.append v h).toList = u.toList ++ v.toList := by
  rfl

@[simp]
theorem BWord.append_head (u v : BWord) (h : u.last < v.head) :
    (u.append v h).head = u.head := by
  rcases u with ⟨_ | ⟨a, xs⟩, hne, _⟩
  · exact (hne rfl).elim
  · rfl

@[simp]
theorem BWord.append_last (u v : BWord) (h : u.last < v.head) :
    (u.append v h).last = v.last := by
  simp [BWord.last, BWord.append, List.getLast_append_of_ne_nil _ v.ne_nil]

@[simp]
theorem BWord.append_len (u v : BWord) (h : u.last < v.head) :
    (u.append v h).len = u.len + v.len := by
  simp [BWord.len, BWord.append]

/-- The strictly increasing word `[0, 1, ..., k]`. -/
def BWord.incWord (k : ℕ) : BWord where
  toList := List.range (k + 1)
  ne_nil := List.range_ne_nil.mpr (Nat.succ_ne_zero k)
  sorted := List.pairwise_lt_range

@[simp]
theorem BWord.incWord_toList (k : ℕ) : (BWord.incWord k).toList = List.range (k + 1) := by
  rfl

@[simp]
theorem BWord.incWord_zero : BWord.incWord 0 = BWord.single 0 := by
  apply BWord.ext
  rfl

@[simp]
theorem BWord.incWord_last (k : ℕ) : (BWord.incWord k).last = k := by
  unfold BWord.last
  simp only [BWord.incWord_toList, List.range_succ, List.getLast_append_singleton]

theorem BWord.incWord_append_single (k : ℕ)
    (h : (BWord.incWord k).last < (BWord.single (k + 1)).head) :
    (BWord.incWord k).append (BWord.single (k + 1)) h = BWord.incWord (k + 1) := by
  apply BWord.ext
  simp [List.range_succ]

private theorem bword_append_eq_cases {u v u₀ v₀ : BWord}
    {h : u.last < v.head} {h₀ : u₀.last < v₀.head}
    (heq : u.append v h = u₀.append v₀ h₀) :
    (u.len < u₀.len ∧ u.last < u₀.last) ∨
      (u₀.len < u.len ∧ v₀.head < v.head) ∨
      (u = u₀ ∧ v = v₀) := by
  have hlist : u.toList ++ v.toList = u₀.toList ++ v₀.toList :=
    congrArg BWord.toList heq
  rcases lt_trichotomy u.len u₀.len with hlt | heqlen | hgt
  · left
    refine ⟨hlt, ?_⟩
    have htake : u.toList = u₀.toList.take u.len := by
      have ht := congrArg (List.take u.len) hlist
      change List.take u.toList.length (u.toList ++ v.toList) = _ at ht
      rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at ht
      exact ht
    let r : List ℕ := u₀.toList.drop u.len
    have hu₀ : u₀.toList = u.toList ++ r := by
      rw [htake, List.take_append_drop]
    have hr : r ≠ [] := by
      intro hnil
      have := congrArg List.length hu₀
      rw [hnil, List.append_nil] at this
      exact (ne_of_lt hlt) this.symm
    have hpair := (List.pairwise_append.mp (hu₀ ▸ u₀.sorted)).2.2
    have hmem : r.head hr ∈ u₀.toList := by
      rw [hu₀]
      exact List.mem_append_right _ (List.head_mem hr)
    exact lt_of_lt_of_le (hpair u.last u.last_mem (r.head hr) (List.head_mem hr))
      (u₀.le_last_of_mem hmem)
  · right; right
    have hinj := List.append_inj hlist heqlen
    exact ⟨BWord.ext hinj.1, BWord.ext hinj.2⟩
  · right; left
    refine ⟨hgt, ?_⟩
    have htake : u₀.toList = u.toList.take u₀.len := by
      have ht := congrArg (List.take u₀.len) hlist.symm
      change List.take u₀.toList.length (u₀.toList ++ v₀.toList) = _ at ht
      rw [List.take_left, List.take_append_of_le_length (le_of_lt hgt)] at ht
      exact ht
    let r : List ℕ := u.toList.drop u₀.len
    have hu : u.toList = u₀.toList ++ r := by
      rw [htake, List.take_append_drop]
    have hr : r ≠ [] := by
      intro hnil
      have := congrArg List.length hu
      rw [hnil, List.append_nil] at this
      exact (ne_of_lt hgt) this.symm
    have hv₀ : v₀.toList = r ++ v.toList := by
      rw [hu, List.append_assoc] at hlist
      exact (List.append_cancel_left hlist).symm
    have hpair := (List.pairwise_append.mp (hv₀ ▸ v₀.sorted)).2.2
    have hmem : r.head hr ∈ v₀.toList := by
      rw [hv₀]
      exact List.mem_append_left _ (List.head_mem hr)
    exact lt_of_le_of_lt (v₀.head_le_of_mem hmem)
      (hpair (r.head hr) (List.head_mem hr) v.head v.head_mem)

/-! ### Part 2: The Lanski Algebra `LanskiAlg` and Unitization `LanskiRing` -/

/-- The Lanski strictly-increasing word algebra over `ZMod 2`. -/
@[ext]
structure LanskiAlg where
  /-- Underlying finitely supported function from `BWord` to `ZMod 2`. -/
  toFinsupp : BWord →₀ ZMod 2

namespace LanskiAlg

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

noncomputable instance : AddCommGroup LanskiAlg where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toFinsupp⟩
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  nsmul n a := ⟨n • a.toFinsupp⟩
  zsmul z a := ⟨z • a.toFinsupp⟩
  add_assoc a b c := by apply LanskiAlg.ext; exact add_assoc _ _ _
  zero_add a := by apply LanskiAlg.ext; exact zero_add _
  add_zero a := by apply LanskiAlg.ext; exact add_zero _
  nsmul_zero a := by apply LanskiAlg.ext; exact zero_smul ℕ _
  nsmul_succ n a := by apply LanskiAlg.ext; exact succ_nsmul _ _
  zsmul_zero' a := by apply LanskiAlg.ext; exact zero_smul ℤ _
  zsmul_succ' n a := by apply LanskiAlg.ext; exact SubNegMonoid.zsmul_succ' n a.toFinsupp
  zsmul_neg' n a := by apply LanskiAlg.ext; exact SubNegMonoid.zsmul_neg' n a.toFinsupp
  sub_eq_add_neg a b := by apply LanskiAlg.ext; exact sub_eq_add_neg _ _
  neg_add_cancel a := by apply LanskiAlg.ext; exact neg_add_cancel _
  add_comm a b := by apply LanskiAlg.ext; exact add_comm _ _

@[simp]
theorem zero_toFinsupp : (0 : LanskiAlg).toFinsupp = 0 := by
  rfl

@[simp]
theorem add_toFinsupp (a b : LanskiAlg) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := by
  rfl

@[simp]
theorem neg_toFinsupp (a : LanskiAlg) :
    (-a).toFinsupp = -a.toFinsupp := by
  rfl

@[simp]
theorem sub_toFinsupp (a b : LanskiAlg) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := by
  rfl

noncomputable instance : Module (ZMod 2) LanskiAlg where
  smul c a := ⟨c • a.toFinsupp⟩
  one_smul a := by apply LanskiAlg.ext; exact one_smul _ _
  mul_smul c d a := by apply LanskiAlg.ext; exact mul_smul _ _ _
  smul_zero c := by apply LanskiAlg.ext; exact smul_zero _
  smul_add c a b := by apply LanskiAlg.ext; exact smul_add _ _ _
  add_smul c d a := by apply LanskiAlg.ext; exact add_smul _ _ _
  zero_smul a := by apply LanskiAlg.ext; exact zero_smul _ _

@[simp]
theorem smul_toFinsupp (c : ZMod 2) (a : LanskiAlg) :
    (c • a).toFinsupp = c • a.toFinsupp := by
  rfl

/-- Basis element `c · u` of `LanskiAlg`. -/
noncomputable def single (u : BWord) (c : ZMod 2) : LanskiAlg :=
  ⟨Finsupp.single u c⟩

@[simp]
theorem single_toFinsupp (u : BWord) (c : ZMod 2) :
    (single u c).toFinsupp = Finsupp.single u c := by rfl

@[simp]
theorem single_zero (u : BWord) : single u 0 = 0 := by
  apply LanskiAlg.ext
  exact Finsupp.single_zero u

private noncomputable def mulFinsupp (f g : BWord →₀ ZMod 2) : BWord →₀ ZMod 2 :=
  f.sum fun u c ↦ g.sum fun v d ↦
    if h : u.last < v.head then Finsupp.single (u.append v h) (c * d) else 0

noncomputable instance : Mul LanskiAlg where
  mul a b := ⟨a.toFinsupp.sum fun u c ↦ b.toFinsupp.sum fun v d ↦
    if h : u.last < v.head then Finsupp.single (u.append v h) (c * d) else 0⟩

private theorem mul_toFinsupp (a b : LanskiAlg) :
    (a * b).toFinsupp = mulFinsupp a.toFinsupp b.toFinsupp := by
  rfl

private theorem mulFinsupp_zero_left (g : BWord →₀ ZMod 2) : mulFinsupp 0 g = 0 := by
  simp [mulFinsupp]

private theorem mulFinsupp_zero_right (f : BWord →₀ ZMod 2) : mulFinsupp f 0 = 0 := by
  simp [mulFinsupp]

private theorem mulFinsupp_add_left (f₁ f₂ g : BWord →₀ ZMod 2) :
    mulFinsupp (f₁ + f₂) g = mulFinsupp f₁ g + mulFinsupp f₂ g := by
  unfold mulFinsupp
  rw [Finsupp.sum_add_index']
  · intro u
    simp
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun v _ ↦ ?_
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private theorem mulFinsupp_add_right (f g₁ g₂ : BWord →₀ ZMod 2) :
    mulFinsupp f (g₁ + g₂) = mulFinsupp f g₁ + mulFinsupp f g₂ := by
  unfold mulFinsupp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun u _ ↦ ?_
  rw [Finsupp.sum_add_index']
  · intro v
    simp
  · intro v d₁ d₂
    split_ifs <;> simp [mul_add, Finsupp.single_add]

private theorem mulFinsupp_single_single (u v : BWord) (c d : ZMod 2) :
    mulFinsupp (Finsupp.single u c) (Finsupp.single v d) =
      if h : u.last < v.head then Finsupp.single (u.append v h) (c * d) else 0 := by
  unfold mulFinsupp
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

theorem single_mul_single (u v : BWord) (c d : ZMod 2) :
    single u c * single v d =
      if h : u.last < v.head then single (u.append v h) (c * d) else 0 := by
  apply LanskiAlg.ext
  rw [mul_toFinsupp, single_toFinsupp, single_toFinsupp, mulFinsupp_single_single]
  split_ifs <;> rfl

private theorem mulFinsupp_assoc (f g k : BWord →₀ ZMod 2) :
    mulFinsupp (mulFinsupp f g) k = mulFinsupp f (mulFinsupp g k) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
      simp only [mulFinsupp_add_left, ih₁, ih₂]
  | single u r =>
      induction g using Finsupp.induction_linear with
      | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
      | add g₁ g₂ ih₁ ih₂ =>
          simp only [mulFinsupp_add_left, mulFinsupp_add_right, ih₁, ih₂]
      | single v s =>
          induction k using Finsupp.induction_linear with
          | zero => simp [mulFinsupp_zero_right]
          | add k₁ k₂ ih₁ ih₂ =>
              simp only [mulFinsupp_add_right, ih₁, ih₂]
          | single w t =>
              rw [mulFinsupp_single_single, mulFinsupp_single_single]
              by_cases h₁ : u.last < v.head
              · by_cases h₂ : v.last < w.head
                · have h₁' : u.last < (v.append w h₂).head := by simpa using h₁
                  have h₂' : (u.append v h₁).last < w.head := by simpa using h₂
                  simp only [h₁, h₂, ↓reduceDIte, mulFinsupp_single_single, h₁', h₂']
                  have happ : (u.append v h₁).append w h₂' = u.append (v.append w h₂) h₁' := by
                    apply BWord.ext
                    simp [List.append_assoc]
                  rw [happ, mul_assoc]
                · simp only [h₁, h₂, ↓reduceDIte, mulFinsupp_zero_right, mulFinsupp_single_single]
                  have h₂' : ¬ (u.append v h₁).last < w.head := by simpa using h₂
                  simp only [h₂', ↓reduceDIte]
              · by_cases h₂ : v.last < w.head
                · simp only [h₁, h₂, ↓reduceDIte, mulFinsupp_zero_left, mulFinsupp_single_single]
                  have h₁' : ¬ u.last < (v.append w h₂).head := by simpa using h₁
                  simp only [h₁', ↓reduceDIte]
                · simp only [h₁, h₂, ↓reduceDIte, mulFinsupp_zero_left, mulFinsupp_zero_right]

noncomputable instance : NonUnitalRing LanskiAlg where
  mul_assoc a b c := by exact LanskiAlg.ext (mulFinsupp_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_mul a := by exact LanskiAlg.ext (mulFinsupp_zero_left a.toFinsupp)
  mul_zero a := by exact LanskiAlg.ext (mulFinsupp_zero_right a.toFinsupp)
  left_distrib a b c := by
    exact LanskiAlg.ext (mulFinsupp_add_right a.toFinsupp b.toFinsupp c.toFinsupp)
  right_distrib a b c := by
    exact LanskiAlg.ext (mulFinsupp_add_left a.toFinsupp b.toFinsupp c.toFinsupp)

private theorem smul_mul_assoc_alg (c : ZMod 2) (a b : LanskiAlg) :
    (c • a) * b = c • (a * b) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

private theorem mul_smul_comm_alg (c : ZMod 2) (a b : LanskiAlg) :
    a * (c • b) = c • (a * b) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Any word in the support of `a * b` is a valid concatenation `u.append v h` of words from the
supports of `a` and `b`. -/
theorem mem_support_mul_elim {a b : LanskiAlg} {w : BWord}
    (hw : w ∈ (a * b).toFinsupp.support) :
    ∃ u ∈ a.toFinsupp.support, ∃ v ∈ b.toFinsupp.support,
      ∃ h : u.last < v.head, w = u.append v h := by
  by_contra hnone
  push Not at hnone
  have hzero : (a * b).toFinsupp w = 0 := by
    rw [mul_toFinsupp, mulFinsupp, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    split_ifs with h
    · rw [Finsupp.single_apply, ite_eq_right_iff]
      intro heq
      exact (hnone u hu v hv h heq.symm).elim
    · exact Finsupp.zero_apply
  exact Finsupp.mem_support_iff.mp hw hzero

/-- Characterization of left annihilators in `LanskiAlg`: for `b ≠ 0`, `a * b = 0` iff every word
in the support of `a` ends at or after the maximum head of words in `b`. -/
theorem mul_eq_zero_iff {a b : LanskiAlg} (hb : b ≠ 0) :
    a * b = 0 ↔ ∀ u ∈ a.toFinsupp.support, b.toFinsupp.support.sup BWord.head ≤ u.last := by
  set H := b.toFinsupp.support.sup BWord.head
  constructor
  · intro hab
    by_contra hnot
    push Not at hnot
    have hb_ne : b.toFinsupp.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hb (LanskiAlg.ext h0)
    obtain ⟨v₀, hv₀, hv₀H⟩ := Finset.exists_mem_eq_sup b.toFinsupp.support hb_ne BWord.head
    let S := a.toFinsupp.support.filter (fun u ↦ u.last < H)
    have hS : S.Nonempty := by
      rcases hnot with ⟨u, hu, hlt⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
    obtain ⟨u₀, hu₀S, hmin⟩ := Finset.exists_min_image S BWord.len hS
    have hu₀ : u₀ ∈ a.toFinsupp.support := (Finset.mem_filter.mp hu₀S).1
    have hu₀_lt : u₀.last < H := (Finset.mem_filter.mp hu₀S).2
    have h₀ : u₀.last < v₀.head := hv₀H ▸ hu₀_lt
    let w := u₀.append v₀ h₀
    have hcoeff : (a * b).toFinsupp w = a.toFinsupp u₀ * b.toFinsupp v₀ := by
      rw [mul_toFinsupp, mulFinsupp, Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_eq_single u₀]
      · rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v₀]
        · simp only [h₀, ↓reduceDIte, w, Finsupp.single_eq_same]
        · intro v hv hvne
          split_ifs with h
          · rw [Finsupp.single_apply, ite_eq_right_iff]
            intro heq
            rcases bword_append_eq_cases heq with ⟨hlt, _⟩ | ⟨hgt, _⟩ | ⟨_, hv_eq⟩
            · exact (lt_irrefl _ hlt).elim
            · exact (lt_irrefl _ hgt).elim
            · exact (hvne hv_eq).elim
          · exact Finsupp.zero_apply
        · intro hv₀'
          exact (hv₀' hv₀).elim
      · intro u hu hune
        rw [Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        split_ifs with h
        · rw [Finsupp.single_apply, ite_eq_right_iff]
          intro heq
          rcases bword_append_eq_cases heq with ⟨hlt, hlast⟩ | ⟨_, hvhead⟩ | ⟨hu_eq, _⟩
          · have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, lt_trans hlast hu₀_lt⟩
            exact (not_le_of_gt hlt (hmin u huS)).elim
          · have hvle : v.head ≤ H := Finset.le_sup (f := BWord.head) hv
            have hltH : H < v.head := by simpa [H, hv₀H] using hvhead
            exact (not_lt_of_ge hvle hltH).elim
          · exact (hune hu_eq).elim
        · exact Finsupp.zero_apply
      · intro hu₀'
        exact (hu₀' hu₀).elim
    have hne0 : a.toFinsupp u₀ * b.toFinsupp v₀ ≠ 0 := by
      have ha₀ : a.toFinsupp u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
      have hb₀ : b.toFinsupp v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
      rcases zmod2_eq_zero_or_one (a.toFinsupp u₀) with h1 | h1
      · exact (ha₀ h1).elim
      · rcases zmod2_eq_zero_or_one (b.toFinsupp v₀) with h2 | h2
        · exact (hb₀ h2).elim
        · rw [h1, h2, mul_one]
          decide
    have h0 : (a * b).toFinsupp w = 0 := by rw [hab, zero_toFinsupp, Finsupp.zero_apply]
    exact hne0 (hcoeff ▸ h0)
  · intro hall
    apply LanskiAlg.ext
    apply Finsupp.ext
    intro w
    rw [zero_toFinsupp, Finsupp.zero_apply]
    by_contra hw
    obtain ⟨u, hu, v, hv, hlt, _⟩ := mem_support_mul_elim (Finsupp.mem_support_iff.mpr hw)
    have hvle : v.head ≤ H := Finset.le_sup (f := BWord.head) hv
    exact not_lt_of_ge (le_trans hvle (hall u hu)) hlt

end LanskiAlg

/-- The unitization `R_A = ZMod 2 × LanskiAlg` of the Lanski algebra. -/
@[ext]
structure LanskiRing where
  /-- Scalar component in `ZMod 2`. -/
  scalar : ZMod 2
  /-- Non-unital algebra component in `LanskiAlg`. -/
  alg : LanskiAlg

namespace LanskiRing

/-- Embed `LanskiAlg` as a two-sided ideal of `LanskiRing`. -/
def ofAlg (a : LanskiAlg) : LanskiRing :=
  ⟨0, a⟩

@[simp]
theorem ofAlg_scalar (a : LanskiAlg) : (ofAlg a).scalar = 0 := by
  rfl

@[simp]
theorem ofAlg_alg (a : LanskiAlg) : (ofAlg a).alg = a := by
  rfl

theorem ofAlg_injective : Function.Injective ofAlg := by
  intro a b h
  exact congrArg LanskiRing.alg h

noncomputable instance : AddCommGroup LanskiRing where
  add x y := ⟨x.scalar + y.scalar, x.alg + y.alg⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.scalar, -x.alg⟩
  sub x y := ⟨x.scalar - y.scalar, x.alg - y.alg⟩
  nsmul n x := ⟨n • x.scalar, n • x.alg⟩
  zsmul z x := ⟨z • x.scalar, z • x.alg⟩
  add_assoc x y z := by apply LanskiRing.ext <;> exact add_assoc _ _ _
  zero_add x := by apply LanskiRing.ext <;> exact zero_add _
  add_zero x := by apply LanskiRing.ext <;> exact add_zero _
  nsmul_zero x := by apply LanskiRing.ext <;> exact zero_smul ℕ _
  nsmul_succ n x := by apply LanskiRing.ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by apply LanskiRing.ext <;> exact zero_smul ℤ _
  zsmul_succ' n x := by
    apply LanskiRing.ext
    · exact SubNegMonoid.zsmul_succ' n x.scalar
    · exact SubNegMonoid.zsmul_succ' n x.alg
  zsmul_neg' n x := by
    apply LanskiRing.ext
    · exact SubNegMonoid.zsmul_neg' n x.scalar
    · exact SubNegMonoid.zsmul_neg' n x.alg
  sub_eq_add_neg x y := by apply LanskiRing.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel x := by apply LanskiRing.ext <;> exact neg_add_cancel _
  add_comm x y := by apply LanskiRing.ext <;> exact add_comm _ _

@[simp]
theorem zero_scalar : (0 : LanskiRing).scalar = 0 := by rfl

@[simp]
theorem zero_alg : (0 : LanskiRing).alg = 0 := by rfl

@[simp]
theorem add_scalar (x y : LanskiRing) : (x + y).scalar = x.scalar + y.scalar := by
  rfl

@[simp]
theorem add_alg (x y : LanskiRing) : (x + y).alg = x.alg + y.alg := by
  rfl

@[simp]
theorem neg_scalar (x : LanskiRing) : (-x).scalar = -x.scalar := by rfl

@[simp]
theorem neg_alg (x : LanskiRing) : (-x).alg = -x.alg := by rfl

@[simp]
theorem sub_scalar (x y : LanskiRing) : (x - y).scalar = x.scalar - y.scalar := by
  rfl

@[simp]
theorem sub_alg (x y : LanskiRing) : (x - y).alg = x.alg - y.alg := by
  rfl

@[simp]
theorem ofAlg_zero : ofAlg 0 = 0 := by
  rfl

@[simp]
theorem ofAlg_add (a b : LanskiAlg) : ofAlg (a + b) = ofAlg a + ofAlg b := by
  apply LanskiRing.ext <;> simp

noncomputable instance : Ring LanskiRing where
  one := ⟨1, 0⟩
  mul x y := ⟨x.scalar * y.scalar, x.scalar • y.alg + y.scalar • x.alg + x.alg * y.alg⟩
  mul_assoc x y z := by
    apply LanskiRing.ext
    · exact mul_assoc _ _ _
    · change (x.scalar * y.scalar) • z.alg + z.scalar • (x.scalar • y.alg + y.scalar • x.alg +
          x.alg * y.alg) + (x.scalar • y.alg + y.scalar • x.alg + x.alg * y.alg) * z.alg =
        x.scalar • (y.scalar • z.alg + z.scalar • y.alg + y.alg * z.alg) +
          (y.scalar * z.scalar) • x.alg + x.alg * (y.scalar • z.alg + z.scalar • y.alg +
          y.alg * z.alg)
      simp only [smul_add, add_mul, mul_add, mul_smul, LanskiAlg.smul_mul_assoc_alg,
        LanskiAlg.mul_smul_comm_alg, mul_assoc]
      have hc1 : z.scalar • x.scalar • y.alg = x.scalar • z.scalar • y.alg := by
        rw [← mul_smul, ← mul_smul, mul_comm]
      have hc2 : z.scalar • y.scalar • x.alg = y.scalar • z.scalar • x.alg := by
        rw [← mul_smul, ← mul_smul, mul_comm]
      rw [hc1, hc2]
      abel
  one_mul x := by
    apply LanskiRing.ext
    · exact one_mul _
    · change (1 : ZMod 2) • x.alg + x.scalar • (0 : LanskiAlg) + 0 * x.alg = x.alg
      simp
  mul_one x := by
    apply LanskiRing.ext
    · exact mul_one _
    · change x.scalar • (0 : LanskiAlg) + (1 : ZMod 2) • x.alg + x.alg * 0 = x.alg
      simp
  zero_mul x := by
    apply LanskiRing.ext
    · exact zero_mul _
    · change (0 : ZMod 2) • x.alg + x.scalar • (0 : LanskiAlg) + 0 * x.alg = 0
      simp
  mul_zero x := by
    apply LanskiRing.ext
    · exact mul_zero _
    · change x.scalar • (0 : LanskiAlg) + (0 : ZMod 2) • x.alg + x.alg * 0 = 0
      simp
  left_distrib x y z := by
    apply LanskiRing.ext
    · exact left_distrib _ _ _
    · change x.scalar • (y.alg + z.alg) + (y.scalar + z.scalar) • x.alg +
          x.alg * (y.alg + z.alg) =
        (x.scalar • y.alg + y.scalar • x.alg + x.alg * y.alg) +
          (x.scalar • z.alg + z.scalar • x.alg + x.alg * z.alg)
      simp only [smul_add, add_smul, mul_add]
      abel
  right_distrib x y z := by
    apply LanskiRing.ext
    · exact right_distrib _ _ _
    · change (x.scalar + y.scalar) • z.alg + z.scalar • (x.alg + y.alg) +
          (x.alg + y.alg) * z.alg =
        (x.scalar • z.alg + z.scalar • x.alg + x.alg * z.alg) +
          (y.scalar • z.alg + z.scalar • y.alg + y.alg * z.alg)
      simp only [smul_add, add_smul, add_mul]
      abel

@[simp]
theorem one_scalar : (1 : LanskiRing).scalar = 1 := by rfl

@[simp]
theorem one_alg : (1 : LanskiRing).alg = 0 := by rfl

@[simp]
theorem mul_scalar (x y : LanskiRing) : (x * y).scalar = x.scalar * y.scalar := by
  rfl

@[simp]
theorem mul_alg (x y : LanskiRing) :
    (x * y).alg = x.scalar • y.alg + y.scalar • x.alg + x.alg * y.alg := by
  rfl

theorem ofAlg_eq_self {x : LanskiRing} (hx : x.scalar = 0) : ofAlg x.alg = x := by
  apply LanskiRing.ext
  · exact hx.symm
  · rfl

theorem ofAlg_mul_ofAlg (a b : LanskiAlg) :
    ofAlg a * ofAlg b = ofAlg (a * b) := by
  apply LanskiRing.ext
  · simp
  · simp

@[simp]
theorem pow_scalar (x : LanskiRing) : ∀ k : ℕ, (x ^ k).scalar = x.scalar ^ k := by
  intro k
  induction k with
  | zero => exact one_scalar
  | succ k ih => rw [pow_succ, mul_scalar (x ^ k) x, ih, pow_succ]

private theorem ofAlg_pow_support (a : LanskiAlg) :
    ∀ k : ℕ, ((ofAlg a) ^ (k + 1)).scalar = 0 ∧
      ∀ w ∈ ((ofAlg a) ^ (k + 1)).alg.toFinsupp.support,
        k + 1 ≤ w.len ∧ w.last ≤ a.toFinsupp.support.sup BWord.last
  | 0 => by
      refine ⟨by simp, fun w hw ↦ ⟨w.len_pos, ?_⟩⟩
      simpa using Finset.le_sup (f := BWord.last) hw
  | k + 1 => by
      obtain ⟨hsk, hwk⟩ := ofAlg_pow_support a k
      rw [pow_succ]
      refine ⟨by simp [hsk], fun w hw ↦ ?_⟩
      have halg : ((ofAlg a) ^ (k + 1) * ofAlg a).alg = ((ofAlg a) ^ (k + 1)).alg * a := by
        simp [hsk]
      rw [halg] at hw
      obtain ⟨u, hu, v, hv, _, rfl⟩ := LanskiAlg.mem_support_mul_elim hw
      have hu_len := (hwk u hu).1
      have hv_len := v.len_pos
      refine ⟨by simp; omega, ?_⟩
      simpa using Finset.le_sup (f := BWord.last) hv

theorem isNilpotent_ofAlg (a : LanskiAlg) : IsNilpotent (ofAlg a) := by
  let D := a.toFinsupp.support.sup BWord.last
  refine ⟨D + 2, ?_⟩
  obtain ⟨hs, hw⟩ := ofAlg_pow_support a (D + 1)
  apply LanskiRing.ext
  · exact hs
  · apply LanskiAlg.ext
    apply Finsupp.ext
    intro w
    rw [LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp, Finsupp.zero_apply]
    by_contra hne
    obtain ⟨hlen, hlast⟩ := hw w (Finsupp.mem_support_iff.mpr hne)
    have hbound := w.len_le_last_add_one
    omega

theorem isNilpotent_of_scalar_eq_zero {x : LanskiRing} (hx : x.scalar = 0) :
    IsNilpotent x := by
  rw [← ofAlg_eq_self hx]
  exact isNilpotent_ofAlg x.alg

theorem isUnit_of_scalar_eq_one {x : LanskiRing} (hx : x.scalar = 1) :
    IsUnit x := by
  have hnil : IsNilpotent (ofAlg x.alg) := isNilpotent_ofAlg x.alg
  rcases hnil with ⟨n, hn⟩
  have hx_eq : x = 1 - (-ofAlg x.alg) := by
    apply LanskiRing.ext <;> simp [hx]
  let y : LanskiRing := ∑ i ∈ Finset.range n, (-ofAlg x.alg) ^ i
  have hy_left : y * x = 1 := by
    rw [hx_eq, geom_sum_mul_neg, neg_pow, hn, mul_zero, sub_zero]
  have hy_right : x * y = 1 := by
    rw [hx_eq, mul_neg_geom_sum, neg_pow, hn, mul_zero, sub_zero]
  exact ⟨⟨x, y, hy_right, hy_left⟩, rfl⟩

theorem mul_eq_zero_iff_of_scalar_eq_zero {r x : LanskiRing}
    (hx0 : x.scalar = 0) (hx : x ≠ 0) :
    r * x = 0 ↔ r.scalar = 0 ∧
      ∀ u ∈ r.alg.toFinsupp.support, x.alg.toFinsupp.support.sup BWord.head ≤ u.last := by
  have hxalg : x.alg ≠ 0 := by
    intro h0
    exact hx (LanskiRing.ext hx0 h0)
  constructor
  · intro hrx
    rcases LanskiAlg.zmod2_eq_zero_or_one r.scalar with hrs | hrs
    · refine ⟨hrs, ?_⟩
      have hmul : r.alg * x.alg = 0 := by
        have h1 := congrArg LanskiRing.alg hrx
        simpa [hrs, hx0] using h1
      exact (LanskiAlg.mul_eq_zero_iff hxalg).mp hmul
    · obtain ⟨u, hu⟩ := isUnit_of_scalar_eq_one hrs
      have hx_zero : x = 0 := by
        have h1 : (↑u⁻¹ : LanskiRing) * (r * x) = 0 := by rw [hrx, mul_zero]
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h1
        exact h1
      exact (hx hx_zero).elim
  · rintro ⟨hrs, hall⟩
    apply LanskiRing.ext
    · simp [hrs, hx0]
    · simp [hrs, hx0, (LanskiAlg.mul_eq_zero_iff hxalg).mpr hall]

end LanskiRing

/-! ### Part 3: Triangular Matrix Ring `TriRing` -/

/-- The triangular matrix ring `T = [[R_A, R_A], [A, R_A]]`. -/
@[ext]
structure TriRing where
  /-- Top-left entry in `LanskiRing`. -/
  r11 : LanskiRing
  /-- Top-right entry in `LanskiRing`. -/
  r12 : LanskiRing
  /-- Bottom-left entry in `LanskiAlg`. -/
  a21 : LanskiAlg
  /-- Bottom-right entry in `LanskiRing`. -/
  r22 : LanskiRing

namespace TriRing

noncomputable instance : AddCommGroup TriRing where
  add x y := ⟨x.r11 + y.r11, x.r12 + y.r12, x.a21 + y.a21, x.r22 + y.r22⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.r11, -x.r12, -x.a21, -x.r22⟩
  sub x y := ⟨x.r11 - y.r11, x.r12 - y.r12, x.a21 - y.a21, x.r22 - y.r22⟩
  nsmul n x := ⟨n • x.r11, n • x.r12, n • x.a21, n • x.r22⟩
  zsmul z x := ⟨z • x.r11, z • x.r12, z • x.a21, z • x.r22⟩
  add_assoc x y z := by apply TriRing.ext <;> exact add_assoc _ _ _
  zero_add x := by apply TriRing.ext <;> exact zero_add _
  add_zero x := by apply TriRing.ext <;> exact add_zero _
  nsmul_zero x := by apply TriRing.ext <;> exact zero_smul ℕ _
  nsmul_succ n x := by apply TriRing.ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by apply TriRing.ext <;> exact zero_smul ℤ _
  zsmul_succ' n x := by
    apply TriRing.ext
    · exact SubNegMonoid.zsmul_succ' n x.r11
    · exact SubNegMonoid.zsmul_succ' n x.r12
    · exact SubNegMonoid.zsmul_succ' n x.a21
    · exact SubNegMonoid.zsmul_succ' n x.r22
  zsmul_neg' n x := by
    apply TriRing.ext
    · exact SubNegMonoid.zsmul_neg' n x.r11
    · exact SubNegMonoid.zsmul_neg' n x.r12
    · exact SubNegMonoid.zsmul_neg' n x.a21
    · exact SubNegMonoid.zsmul_neg' n x.r22
  sub_eq_add_neg x y := by apply TriRing.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel x := by apply TriRing.ext <;> exact neg_add_cancel _
  add_comm x y := by apply TriRing.ext <;> exact add_comm _ _

@[simp]
theorem zero_r11 : (0 : TriRing).r11 = 0 := by rfl

@[simp]
theorem zero_r12 : (0 : TriRing).r12 = 0 := by rfl

@[simp]
theorem zero_a21 : (0 : TriRing).a21 = 0 := by rfl

@[simp]
theorem zero_r22 : (0 : TriRing).r22 = 0 := by rfl

@[simp]
theorem add_r11 (x y : TriRing) : (x + y).r11 = x.r11 + y.r11 := by
  rfl

@[simp]
theorem add_r12 (x y : TriRing) : (x + y).r12 = x.r12 + y.r12 := by
  rfl

@[simp]
theorem add_a21 (x y : TriRing) : (x + y).a21 = x.a21 + y.a21 := by
  rfl

@[simp]
theorem add_r22 (x y : TriRing) : (x + y).r22 = x.r22 + y.r22 := by
  rfl

@[simp]
theorem neg_r11 (x : TriRing) : (-x).r11 = -x.r11 := by rfl

@[simp]
theorem neg_r12 (x : TriRing) : (-x).r12 = -x.r12 := by rfl

@[simp]
theorem neg_a21 (x : TriRing) : (-x).a21 = -x.a21 := by rfl

@[simp]
theorem neg_r22 (x : TriRing) : (-x).r22 = -x.r22 := by rfl

@[simp]
theorem sub_r11 (x y : TriRing) : (x - y).r11 = x.r11 - y.r11 := by
  rfl

@[simp]
theorem sub_r12 (x y : TriRing) : (x - y).r12 = x.r12 - y.r12 := by
  rfl

@[simp]
theorem sub_a21 (x y : TriRing) : (x - y).a21 = x.a21 - y.a21 := by
  rfl

@[simp]
theorem sub_r22 (x y : TriRing) : (x - y).r22 = x.r22 - y.r22 := by
  rfl

theorem ext_ofAlg {x y : TriRing}
    (h11 : x.r11 = y.r11) (h12 : x.r12 = y.r12)
    (h21 : LanskiRing.ofAlg x.a21 = LanskiRing.ofAlg y.a21) (h22 : x.r22 = y.r22) :
    x = y := by
  exact TriRing.ext h11 h12 (LanskiRing.ofAlg_injective h21) h22

/-- Matrix multiplication on `TriRing`. -/
noncomputable def mulTri (x y : TriRing) : TriRing where
  r11 := x.r11 * y.r11 + x.r12 * LanskiRing.ofAlg y.a21
  r12 := x.r11 * y.r12 + x.r12 * y.r22
  a21 := (LanskiRing.ofAlg x.a21 * y.r11 + x.r22 * LanskiRing.ofAlg y.a21).alg
  r22 := LanskiRing.ofAlg x.a21 * y.r12 + x.r22 * y.r22

theorem mulTri_a21_ofAlg (x y : TriRing) :
    LanskiRing.ofAlg (mulTri x y).a21 =
      LanskiRing.ofAlg x.a21 * y.r11 + x.r22 * LanskiRing.ofAlg y.a21 := by
  change LanskiRing.ofAlg (LanskiRing.ofAlg x.a21 * y.r11 + x.r22 * LanskiRing.ofAlg y.a21).alg = _
  apply LanskiRing.ofAlg_eq_self
  simp

noncomputable instance : Ring TriRing where
  one := ⟨1, 0, 0, 1⟩
  mul := mulTri
  mul_assoc x y z := by
    apply ext_ofAlg
    · change (x.r11 * y.r11 + x.r12 * LanskiRing.ofAlg y.a21) * z.r11 +
          (x.r11 * y.r12 + x.r12 * y.r22) * LanskiRing.ofAlg z.a21 =
        x.r11 * (y.r11 * z.r11 + y.r12 * LanskiRing.ofAlg z.a21) +
          x.r12 * LanskiRing.ofAlg (mulTri y z).a21
      rw [mulTri_a21_ofAlg]
      simp only [mul_add, add_mul, mul_assoc]
      abel
    · change (x.r11 * y.r11 + x.r12 * LanskiRing.ofAlg y.a21) * z.r12 +
          (x.r11 * y.r12 + x.r12 * y.r22) * z.r22 =
        x.r11 * (y.r11 * z.r12 + y.r12 * z.r22) +
          x.r12 * (LanskiRing.ofAlg y.a21 * z.r12 + y.r22 * z.r22)
      simp only [mul_add, add_mul, mul_assoc]
      abel
    · change LanskiRing.ofAlg (mulTri (mulTri x y) z).a21 =
        LanskiRing.ofAlg (mulTri x (mulTri y z)).a21
      rw [mulTri_a21_ofAlg, mulTri_a21_ofAlg, mulTri_a21_ofAlg, mulTri_a21_ofAlg]
      change (LanskiRing.ofAlg x.a21 * y.r11 + x.r22 * LanskiRing.ofAlg y.a21) * z.r11 +
          (LanskiRing.ofAlg x.a21 * y.r12 + x.r22 * y.r22) * LanskiRing.ofAlg z.a21 =
        LanskiRing.ofAlg x.a21 * (y.r11 * z.r11 + y.r12 * LanskiRing.ofAlg z.a21) +
          x.r22 * (LanskiRing.ofAlg y.a21 * z.r11 + y.r22 * LanskiRing.ofAlg z.a21)
      simp only [mul_add, add_mul, mul_assoc]
      abel
    · change LanskiRing.ofAlg (mulTri x y).a21 * z.r12 +
          (LanskiRing.ofAlg x.a21 * y.r12 + x.r22 * y.r22) * z.r22 =
        LanskiRing.ofAlg x.a21 * (y.r11 * z.r12 + y.r12 * z.r22) +
          x.r22 * (LanskiRing.ofAlg y.a21 * z.r12 + y.r22 * z.r22)
      rw [mulTri_a21_ofAlg]
      simp only [mul_add, add_mul, mul_assoc]
      abel
  one_mul x := by
    apply ext_ofAlg
    · change 1 * x.r11 + 0 * LanskiRing.ofAlg x.a21 = x.r11; simp
    · change 1 * x.r12 + 0 * x.r22 = x.r12; simp
    · change LanskiRing.ofAlg (mulTri ⟨1, 0, 0, 1⟩ x).a21 = LanskiRing.ofAlg x.a21
      rw [mulTri_a21_ofAlg]
      simp
    · change LanskiRing.ofAlg 0 * x.r12 + 1 * x.r22 = x.r22; simp
  mul_one x := by
    apply ext_ofAlg
    · change x.r11 * 1 + x.r12 * LanskiRing.ofAlg 0 = x.r11; simp
    · change x.r11 * 0 + x.r12 * 1 = x.r12; simp
    · change LanskiRing.ofAlg (mulTri x ⟨1, 0, 0, 1⟩).a21 = LanskiRing.ofAlg x.a21
      rw [mulTri_a21_ofAlg]
      simp
    · change LanskiRing.ofAlg x.a21 * 0 + x.r22 * 1 = x.r22; simp
  zero_mul x := by
    apply ext_ofAlg
    · change 0 * x.r11 + 0 * LanskiRing.ofAlg x.a21 = 0; simp
    · change 0 * x.r12 + 0 * x.r22 = 0; simp
    · change LanskiRing.ofAlg (mulTri 0 x).a21 = LanskiRing.ofAlg (0 : TriRing).a21
      rw [mulTri_a21_ofAlg]
      simp
    · change LanskiRing.ofAlg 0 * x.r12 + 0 * x.r22 = 0; simp
  mul_zero x := by
    apply ext_ofAlg
    · change x.r11 * 0 + x.r12 * LanskiRing.ofAlg 0 = 0; simp
    · change x.r11 * 0 + x.r12 * 0 = 0; simp
    · change LanskiRing.ofAlg (mulTri x 0).a21 = LanskiRing.ofAlg (0 : TriRing).a21
      rw [mulTri_a21_ofAlg]
      simp
    · change LanskiRing.ofAlg x.a21 * 0 + x.r22 * 0 = 0; simp
  left_distrib x y z := by
    apply ext_ofAlg
    · change x.r11 * (y.r11 + z.r11) + x.r12 * LanskiRing.ofAlg (y.a21 + z.a21) =
        (x.r11 * y.r11 + x.r12 * LanskiRing.ofAlg y.a21) +
          (x.r11 * z.r11 + x.r12 * LanskiRing.ofAlg z.a21)
      simp only [LanskiRing.ofAlg_add, mul_add]; abel
    · change x.r11 * (y.r12 + z.r12) + x.r12 * (y.r22 + z.r22) =
        (x.r11 * y.r12 + x.r12 * y.r22) + (x.r11 * z.r12 + x.r12 * z.r22)
      simp only [mul_add]; abel
    · change LanskiRing.ofAlg (mulTri x (y + z)).a21 =
        LanskiRing.ofAlg (mulTri x y + mulTri x z).a21
      simp only [add_a21, LanskiRing.ofAlg_add, mulTri_a21_ofAlg, add_r11, mul_add]
      abel
    · change LanskiRing.ofAlg x.a21 * (y.r12 + z.r12) + x.r22 * (y.r22 + z.r22) =
        (LanskiRing.ofAlg x.a21 * y.r12 + x.r22 * y.r22) +
          (LanskiRing.ofAlg x.a21 * z.r12 + x.r22 * z.r22)
      simp only [mul_add]; abel
  right_distrib x y z := by
    apply ext_ofAlg
    · change (x.r11 + y.r11) * z.r11 + (x.r12 + y.r12) * LanskiRing.ofAlg z.a21 =
        (x.r11 * z.r11 + x.r12 * LanskiRing.ofAlg z.a21) +
          (y.r11 * z.r11 + y.r12 * LanskiRing.ofAlg z.a21)
      simp only [add_mul]; abel
    · change (x.r11 + y.r11) * z.r12 + (x.r12 + y.r12) * z.r22 =
        (x.r11 * z.r12 + x.r12 * z.r22) + (y.r11 * z.r12 + y.r12 * z.r22)
      simp only [add_mul]; abel
    · change LanskiRing.ofAlg (mulTri (x + y) z).a21 =
        LanskiRing.ofAlg (mulTri x z + mulTri y z).a21
      simp only [add_a21, LanskiRing.ofAlg_add, mulTri_a21_ofAlg, add_r22, add_mul]
      abel
    · change LanskiRing.ofAlg (x.a21 + y.a21) * z.r12 + (x.r22 + y.r22) * z.r22 =
        (LanskiRing.ofAlg x.a21 * z.r12 + x.r22 * z.r22) +
          (LanskiRing.ofAlg y.a21 * z.r12 + y.r22 * z.r22)
      simp only [LanskiRing.ofAlg_add, add_mul]; abel

@[simp]
theorem one_r11 : (1 : TriRing).r11 = 1 := by rfl

@[simp]
theorem one_r12 : (1 : TriRing).r12 = 0 := by rfl

@[simp]
theorem one_a21 : (1 : TriRing).a21 = 0 := by rfl

@[simp]
theorem one_r22 : (1 : TriRing).r22 = 1 := by rfl

@[simp]
theorem mul_r11 (x y : TriRing) :
    (x * y).r11 = x.r11 * y.r11 + x.r12 * LanskiRing.ofAlg y.a21 := by
  rfl

@[simp]
theorem mul_r12 (x y : TriRing) :
    (x * y).r12 = x.r11 * y.r12 + x.r12 * y.r22 := by
  rfl

@[simp]
theorem mul_a21_ofAlg (x y : TriRing) :
    LanskiRing.ofAlg (x * y).a21 =
      LanskiRing.ofAlg x.a21 * y.r11 + x.r22 * LanskiRing.ofAlg y.a21 := by
  exact mulTri_a21_ofAlg x y

@[simp]
theorem mul_r22 (x y : TriRing) :
    (x * y).r22 = LanskiRing.ofAlg x.a21 * y.r12 + x.r22 * y.r22 := by
  rfl

end TriRing

end Papers.arxiv_2109_14043
