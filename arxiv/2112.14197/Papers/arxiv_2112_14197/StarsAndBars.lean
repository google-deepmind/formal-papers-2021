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
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Fintype.BigOperators

/-!
# Stars-and-Bars Bin Counts and Deterministic Twin Extension

Stars-and-bars bin decomposition, `s`-provider moments, and deterministic twin extension for
Section 3.3 (Lemma 3.4 `\label{k2k+1}` and Remark 3.6 `\label{simpler}`) of
Dudek–Grytczuk–Ruciński, *Long twins in random words* (`arXiv:2112.14197v3`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Bins and Stars-and-Bars Bijection -/

section StarsAndBars

/-- Number of elements of `Fin N` outside `A` in bin `b : Fin (n + 1)` (having `b.val` elements
of `A` strictly preceding them). -/
def binCount {N n : ℕ} (A : Finset (Fin N)) (b : Fin (n + 1)) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter fun x ↦ x ∉ A ∧ (A.filter (· < x)).card = b.val).card

lemma binCount_def {N n : ℕ} (A : Finset (Fin N)) (b : Fin (n + 1)) :
    binCount A b = ((Finset.univ : Finset (Fin N)).filter fun x ↦
      x ∉ A ∧ (A.filter (· < x)).card = b.val).card := by rfl

private def binOf {N : ℕ} (n : ℕ) (A : Finset (Fin N)) (x : Fin N) : Fin (n + 1) :=
  ⟨min (A.filter (· < x)).card n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private lemma binOf_val {N n : ℕ} {A : Finset (Fin N)} (hA : A.card ≤ n) (x : Fin N) :
    (binOf n A x).val = (A.filter (· < x)).card :=
  Nat.min_eq_left ((Finset.card_filter_le _ _).trans hA)

/-- The bin counts of an `n`-element subset `A : Finset (Fin N)` sum to `N - n`. -/
theorem sum_binCount {N n : ℕ} {A : Finset (Fin N)} (hA : A.card = n) :
    ∑ b : Fin (n + 1), binCount A b = N - n := by
  calc ∑ b : Fin (n + 1), binCount A b
      = ∑ b : Fin (n + 1), (Aᶜ.filter fun x ↦ binOf n A x = b).card :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [binCount_def]; congr 1; ext x; simp [Finset.mem_compl, Fin.ext_iff, binOf_val hA.le]
    _ = (Aᶜ.filter fun x ↦ binOf n A x ∈ (Finset.univ : Finset (Fin (n + 1)))).card :=
        Finset.sum_card_fiberwise_eq_card_filter Aᶜ Finset.univ (binOf n A)
    _ = N - n := by simp [Finset.card_compl, Fintype.card_fin, hA]

/-- Position `i.val + ∑_{b ≤ i} c b` of the `i`-th element of a subset with bin counts `c`. -/
def binsPos {n : ℕ} (c : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  i.val + ∑ b : Fin (n + 1) with b.val ≤ i.val, c b

lemma binsPos_def {n : ℕ} (c : Fin (n + 1) → ℕ) (i : Fin n) :
    binsPos c i = i.val + ∑ b : Fin (n + 1) with b.val ≤ i.val, c b := by rfl

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k :=
  (Finset.card_bij (fun (j : Fin n) _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ let hmk := Finset.mem_range.mp hm
      ⟨⟨m, lt_of_lt_of_le hmk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩)).trans
    (Finset.card_range k)

private lemma card_filter_lt_orderEmbOfFin {N n : ℕ} {A : Finset (Fin N)} (hA : A.card = n)
    (i : Fin n) : (A.filter (· < A.orderEmbOfFin hA i)).card = i.val := by
  let e := A.orderEmbOfFin hA
  have hset : A.filter (· < e i) =
      (Finset.univ.filter fun j : Fin n ↦ j.val < i.val).map e.toEmbedding := by
    ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hxA, hlt⟩ ↦ ?_, fun ⟨j, hj, hjx⟩ ↦
      hjx ▸ ⟨Finset.orderEmbOfFin_mem A hA j, e.strictMono hj⟩⟩
    let j := (A.orderIsoOfFin hA).symm ⟨x, hxA⟩
    have hej : e j = x := by change ((A.orderIsoOfFin hA) j).1 = x; simp [j]
    exact ⟨j, by change j < i; rw [← e.lt_iff_lt, hej]; exact hlt, hej⟩
  rw [hset, Finset.card_map, card_filter_val_lt i.isLt.le]

private lemma lt_orderEmbOfFin_iff_card_filter_le {N n : ℕ} {A : Finset (Fin N)}
    (hA : A.card = n) {x : Fin N} (hx : x ∉ A) (i : Fin n) :
    x < A.orderEmbOfFin hA i ↔ (A.filter (· < x)).card ≤ i.val := by
  let e := A.orderEmbOfFin hA
  refine ⟨fun hlt ↦ (card_filter_lt_orderEmbOfFin hA i) ▸ Finset.card_le_card fun y hy ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hlt⟩,
    fun hle ↦ by_contra fun hnot ↦ ?_⟩
  have hlt := lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ hx (h ▸ Finset.orderEmbOfFin_mem A hA i))
  have hc := Finset.card_le_card (s := insert (e i) (A.filter (· < e i)))
    (t := A.filter (· < x)) fun y hy ↦ by
      rw [Finset.mem_insert, Finset.mem_filter] at hy; rw [Finset.mem_filter]
      rcases hy with rfl | ⟨hyA, hy_lt⟩
      · exact ⟨Finset.orderEmbOfFin_mem A hA i, hlt⟩
      · exact ⟨hyA, hy_lt.trans hlt⟩
  rw [Finset.card_insert_of_notMem (by simp), card_filter_lt_orderEmbOfFin hA i] at hc; omega

/-- The `i`-th element of `A` lies at position `i.val + ∑_{b ≤ i} binCount A b`. -/
theorem val_orderEmbOfFin_eq_binsPos {N n : ℕ} {A : Finset (Fin N)} (hA : A.card = n)
    (i : Fin n) : (A.orderEmbOfFin hA i).val = binsPos (binCount A) i := by
  let e := A.orderEmbOfFin hA
  have hval := (card_filter_val_lt (e i).isLt.le).symm
  change (e i).val = (Finset.univ.filter fun x : Fin N ↦ x < e i).card at hval
  rw [← (Finset.univ.filter fun x : Fin N ↦ x < e i).card_filter_add_card_filter_not (· ∈ A)]
    at hval
  have h1 : ((Finset.univ.filter fun x : Fin N ↦ x < e i).filter (· ∈ A)).card = i.val := by
    rw [← card_filter_lt_orderEmbOfFin hA i]; congr 1; ext x; simp [e, and_comm]
  have h2 : ((Finset.univ.filter fun x : Fin N ↦ x < e i).filter (· ∉ A)).card =
      ∑ b : Fin (n + 1) with b.val ≤ i.val, binCount A b := by
    have h2s : ((Finset.univ.filter fun x : Fin N ↦ x < e i).filter (· ∉ A)) = Aᶜ.filter fun x ↦
        binOf n A x ∈ Finset.univ.filter fun b : Fin (n + 1) ↦ b.val ≤ i.val := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        binOf_val hA.le]
      exact ⟨fun ⟨hlt, hx⟩ ↦ ⟨hx, (lt_orderEmbOfFin_iff_card_filter_le hA hx i).mp hlt⟩,
        fun ⟨hx, hle⟩ ↦ ⟨(lt_orderEmbOfFin_iff_card_filter_le hA hx i).mpr hle, hx⟩⟩
    rw [h2s, ← Finset.sum_card_fiberwise_eq_card_filter Aᶜ _ (binOf n A)]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [binCount_def]; congr 1; ext x; simp [Finset.mem_compl, Fin.ext_iff, binOf_val hA.le]
  rw [hval, h1, h2, binsPos_def]

private lemma binsPos_lt {N n : ℕ} (hn : n ≤ N) {c : Fin (n + 1) → ℕ}
    (hc : ∑ b : Fin (n + 1), c b = N - n) (i : Fin n) : binsPos c i < N := by
  have hs := hc ▸ Finset.sum_le_sum_of_subset
    (Finset.filter_subset (fun b : Fin (n + 1) ↦ b.val ≤ i.val) Finset.univ) (f := c)
  have hi := i.isLt; rw [binsPos_def]; omega

private lemma binsPos_strictMono {n : ℕ} (c : Fin (n + 1) → ℕ) : StrictMono (binsPos c) := by
  intro i j hij
  have hsum : ∑ b : Fin (n + 1) with b.val ≤ i.val, c b ≤
      ∑ b : Fin (n + 1) with b.val ≤ j.val, c b := Finset.sum_le_sum_of_subset fun b hb ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans (le_of_lt hij)⟩
  rw [binsPos_def, binsPos_def]; have hij' : i.val < j.val := hij; omega

/-- Order embedding `Fin n ↪o Fin N` placing `i` at `binsPos c i` when `∑ b, c b = N - n`. -/
def binsOrderEmb {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) : Fin n ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨binsPos c i, binsPos_lt hn hc i⟩)
    (fun _ _ hij ↦ binsPos_strictMono c hij)

@[simp] lemma val_binsOrderEmb {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) (i : Fin n) :
    (binsOrderEmb hn c hc i).val = binsPos c i := by rw [binsOrderEmb]; rfl

/-- The `n`-element subset of `Fin N` reconstructed from a bin-count vector `c : Fin (n + 1) → ℕ`
with `∑ b, c b = N - n`. -/
def binsToFinset {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) : Finset (Fin N) :=
  Finset.univ.map (binsOrderEmb hn c hc).toEmbedding

lemma binsToFinset_def {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) :
    binsToFinset hn c hc = Finset.univ.map (binsOrderEmb hn c hc).toEmbedding := by rfl

private lemma mem_binsToFinset {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) {x : Fin N} :
    x ∈ binsToFinset hn c hc ↔ ∃ j : Fin n, binsOrderEmb hn c hc j = x := by
  simp [binsToFinset_def]

@[simp] lemma card_binsToFinset {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) : (binsToFinset hn c hc).card = n := by
  rw [binsToFinset_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma binsToFinset_mem_powersetCard {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) :
    binsToFinset hn c hc ∈ (Finset.univ : Finset (Fin N)).powersetCard n :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_binsToFinset hn c hc⟩

/-- Reconstructing a subset from its bin counts `binCount A` recovers `A`. -/
theorem binsToFinset_binCount {N n : ℕ} (hn : n ≤ N) {A : Finset (Fin N)} (hA : A.card = n) :
    binsToFinset hn (binCount A) (sum_binCount hA) = A := by
  have hemb : binsOrderEmb hn (binCount A) (sum_binCount hA) = A.orderEmbOfFin hA := by
    ext i; rw [val_binsOrderEmb, val_orderEmbOfFin_eq_binsPos hA i]
  ext x; rw [mem_binsToFinset, hemb]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem A hA i, fun hx ↦
    ⟨(A.orderIsoOfFin hA).symm ⟨x, hx⟩, by
      change ((A.orderIsoOfFin hA) ((A.orderIsoOfFin hA).symm ⟨x, hx⟩)).1 = x; simp⟩⟩

private def binStart {n : ℕ} (c : Fin (n + 1) → ℕ) (b : Fin (n + 1)) : ℕ :=
  b.val + ∑ b' : Fin (n + 1) with b'.val < b.val, c b'

private lemma binStart_add_eq {n : ℕ} (c : Fin (n + 1) → ℕ) (b : Fin (n + 1)) :
    binStart c b + c b = b.val + ∑ b' : Fin (n + 1) with b'.val ≤ b.val, c b' := by
  have hset : (Finset.univ.filter fun b' : Fin (n + 1) ↦ b'.val ≤ b.val) =
      insert b (Finset.univ.filter fun b' : Fin (n + 1) ↦ b'.val < b.val) := by
    ext b'; simp [Fin.ext_iff]; omega
  rw [binStart, hset, Finset.sum_insert (by simp)]; ring

/-- Reconstructing `A = binsToFinset hn c hc` recovers the exact bin counts `c`. -/
theorem binCount_binsToFinset {N n : ℕ} (hn : n ≤ N) (c : Fin (n + 1) → ℕ)
    (hc : ∑ b : Fin (n + 1), c b = N - n) (b : Fin (n + 1)) :
    binCount (binsToFinset hn c hc) b = c b := by
  set A := binsToFinset hn c hc
  have hmemA : ∀ x, x ∈ A ↔ ∃ j : Fin n, binsOrderEmb hn c hc j = x :=
    fun _ ↦ mem_binsToFinset hn c hc
  have hle_bin : ∀ b' : Fin (n + 1), c b' ≤ binCount A b' := fun b' ↦ by
    have hlt_b : ∀ j : Fin n, j.val < b'.val → (binsOrderEmb hn c hc j).val < binStart c b' :=
      fun j hj ↦ by
        have hs : ∑ k : Fin (n + 1) with k.val ≤ j.val, c k ≤
            ∑ k : Fin (n + 1) with k.val < b'.val, c k := Finset.sum_le_sum_of_subset fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hj⟩
        rw [val_binsOrderEmb, binsPos_def, binStart]; omega
    have hge_b : ∀ j : Fin n, b'.val ≤ j.val →
        binStart c b' + c b' ≤ (binsOrderEmb hn c hc j).val := fun j hj ↦ by
      have hs : ∑ k : Fin (n + 1) with k.val ≤ b'.val, c k ≤
          ∑ k : Fin (n + 1) with k.val ≤ j.val, c k := Finset.sum_le_sum_of_subset fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hj⟩
      rw [binStart_add_eq, val_binsOrderEmb, binsPos_def]; omega
    have hleN : binStart c b' + c b' ≤ N := by
      rw [binStart_add_eq]
      have hs := hc ▸ Finset.sum_le_sum_of_subset
        (Finset.filter_subset (fun k : Fin (n + 1) ↦ k.val ≤ b'.val) Finset.univ) (f := c)
      have hb := Nat.lt_succ_iff.mp b'.isLt; omega
    rw [binCount_def, show c b' = (Finset.univ : Finset (Fin (c b'))).card by simp]
    refine Finset.card_le_card_of_injOn (fun t : Fin (c b') ↦
        ⟨binStart c b' + t.val, by have := t.isLt; omega⟩) ?_
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    intro t _; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnotA : (⟨binStart c b' + t.val, by have := t.isLt; omega⟩ : Fin N) ∉ A := fun hx ↦ by
      obtain ⟨j, hj⟩ := (hmemA _).mp hx
      have hjv : (binsOrderEmb hn c hc j).val = binStart c b' + t.val := congrArg Fin.val hj
      rcases lt_or_ge j.val b'.val with hjb | hbj
      · have := hlt_b j hjb; omega
      · have := hge_b j hbj; have := t.isLt; omega
    have hflt : A.filter (· < ⟨binStart c b' + t.val, by have := t.isLt; omega⟩) =
        (Finset.univ.filter fun j : Fin n ↦ j.val < b'.val).map
          (binsOrderEmb hn c hc).toEmbedding := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, hmemA]
      refine ⟨fun ⟨⟨j, hjy⟩, hyx⟩ ↦ ⟨j, by_contra fun hnot ↦ ?_, hjy⟩,
        fun ⟨j, hj, hjy⟩ ↦ ⟨⟨j, hjy⟩, hjy ▸ Fin.val_fin_lt.mp
          (lt_of_lt_of_le (hlt_b j hj) (Nat.le_add_right _ _))⟩⟩
      have := hge_b j (not_lt.mp hnot)
      have hyl : (binsOrderEmb hn c hc j).val < binStart c b' + t.val := hjy ▸ hyx
      have := t.isLt; omega
    exact ⟨hnotA, by rw [hflt, Finset.card_map, card_filter_val_lt (Nat.lt_succ_iff.mp b'.isLt)]⟩
  have hsum : ∑ b' : Fin (n + 1), binCount A b' = ∑ b' : Fin (n + 1), c b' := by
    rw [sum_binCount (card_binsToFinset hn c hc), hc]
  exact ((Finset.sum_eq_sum_iff_of_le fun b' _ ↦ hle_bin b').mp hsum.symm b
    (Finset.mem_univ b)).symm

/-- Stars-and-bars bijection between `n`-element subsets of `Fin N` and bin-count vectors
`c : Fin (n + 1) → ℕ` summing to `N - n` (when `n ≤ N`). -/
def powersetCardEquivBinCounts {N n : ℕ} (hn : n ≤ N) :
    {A : Finset (Fin N) // A ∈ (Finset.univ : Finset (Fin N)).powersetCard n} ≃
      {c : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), c b = N - n} where
  toFun A := ⟨binCount A.1, sum_binCount (Finset.mem_powersetCard.mp A.2).2⟩
  invFun c := ⟨binsToFinset hn c.1 c.2, binsToFinset_mem_powersetCard hn c.1 c.2⟩
  left_inv A := Subtype.ext (binsToFinset_binCount hn (Finset.mem_powersetCard.mp A.2).2)
  right_inv c := Subtype.ext (funext fun b ↦ binCount_binsToFinset hn c.1 c.2 b)

@[simp] lemma powersetCardEquivBinCounts_apply {N n : ℕ} (hn : n ≤ N)
    (A : {A : Finset (Fin N) // A ∈ (Finset.univ : Finset (Fin N)).powersetCard n}) :
    (powersetCardEquivBinCounts hn A).1 = binCount A.1 := by rfl

@[simp] lemma powersetCardEquivBinCounts_symm_apply {N n : ℕ} (hn : n ≤ N)
    (c : {c : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), c b = N - n}) :
    ((powersetCardEquivBinCounts hn).symm c).1 = binsToFinset hn c.1 c.2 := by rfl

/-- Classical stars-and-bars count:
`Nat.card {c : Fin (n + 1) → ℕ // ∑ b, c b = M} = (n + M).choose M`. -/
theorem card_binCounts (n M : ℕ) :
    Nat.card {c : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), c b = M} = (n + M).choose M := by
  have heq : {c : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), c b = M} =
      {c : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), c b = (n + M) - n} := by simp
  rw [heq, ← Nat.card_congr (powersetCardEquivBinCounts (Nat.le_add_right n M)),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_symm_of_eq_add rfl]

/-- Exact number of `n`-element subsets `A ⊆ Fin N` satisfying `∀ b, f b ≤ binCount A b`. -/
theorem card_powersetCard_filter_binCount_ge {N n : ℕ} (hn : n ≤ N) (f : Fin (n + 1) → ℕ) :
    ((Finset.univ.powersetCard n : Finset (Finset (Fin N))).filter
      fun A ↦ ∀ b, f b ≤ binCount A b).card =
      if ∑ b, f b ≤ N - n then (N - ∑ b, f b).choose ((N - n) - ∑ b, f b) else 0 := by
  by_cases hS : ∑ b : Fin (n + 1), f b ≤ N - n
  · rw [ite_eq_left hS]
    let e₁ : {A : Finset (Fin N) // A ∈ ((Finset.univ.powersetCard n :
          Finset (Finset (Fin N))).filter fun A ↦ ∀ b, f b ≤ binCount A b)} ≃
        {c : Fin (n + 1) → ℕ // ∑ b, c b = N - n ∧ ∀ b, f b ≤ c b} :=
      { toFun := fun A ↦ let h := Finset.mem_filter.mp A.2
          ⟨binCount A.1, sum_binCount (Finset.mem_powersetCard.mp h.1).2, h.2⟩
        invFun := fun c ↦ let A := (powersetCardEquivBinCounts hn).symm ⟨c.1, c.2.1⟩
          ⟨A.1, Finset.mem_filter.mpr ⟨A.2, fun b ↦ by
            have := c.2.2 b; rwa [powersetCardEquivBinCounts_symm_apply, binCount_binsToFinset]⟩⟩
        left_inv := fun A ↦ Subtype.ext <|
          binsToFinset_binCount hn (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2
        right_inv := fun c ↦ Subtype.ext <| funext fun b ↦ by
          dsimp only; rw [powersetCardEquivBinCounts_symm_apply, binCount_binsToFinset] }
    let e₂ : {c : Fin (n + 1) → ℕ // ∑ b, c b = N - n ∧ ∀ b, f b ≤ c b} ≃
        {d : Fin (n + 1) → ℕ // ∑ b : Fin (n + 1), d b = (N - n) - ∑ b : Fin (n + 1), f b} :=
      { toFun := fun c ↦ ⟨fun b ↦ c.1 b - f b, Nat.eq_sub_of_add_eq
          ((Finset.sum_add_distrib.symm.trans
            (Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel (c.2.2 b))).trans c.2.1)⟩
        invFun := fun d ↦ ⟨fun b ↦ d.1 b + f b,
          by rw [Finset.sum_add_distrib, d.2, Nat.sub_add_cancel hS], fun _ ↦ Nat.le_add_left _ _⟩
        left_inv := fun c ↦ Subtype.ext <| funext fun b ↦ Nat.sub_add_cancel (c.2.2 b)
        right_inv := fun d ↦ Subtype.ext <| funext fun b ↦ Nat.add_sub_cancel _ _ }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (e₁.trans e₂),
      card_binCounts, show n + ((N - n) - ∑ b, f b) = N - ∑ b, f b by omega]
  · rw [ite_eq_right hS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hle
    have hs := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hle b
    rw [sum_binCount (Finset.mem_powersetCard.mp hA).2] at hs; exact hS hs

end StarsAndBars

/-! ### 2. Uniform Subset Probabilities and `s`-Provider Moments -/

section UniformSubsetProb

/-- Tail ratio `\binom{N - \ell}{M - \ell} / \binom{N}{M}`, guarded to `0` when `M < ℓ`. -/
noncomputable def binTailProb (N M l : ℕ) : ℝ :=
  if l ≤ M then (((N - l).choose (M - l) : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) else 0

lemma binTailProb_def (N M l : ℕ) : binTailProb N M l =
    if l ≤ M then (((N - l).choose (M - l) : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) else 0 := by rfl

lemma binTailProb_of_le {N M l : ℕ} (hl : l ≤ M) :
    binTailProb N M l = (((N - l).choose (M - l) : ℕ) : ℝ) / ((N.choose M : ℕ) : ℝ) := by
  simp [binTailProb_def, hl]

@[simp] lemma binTailProb_of_gt {N M l : ℕ} (hl : M < l) : binTailProb N M l = 0 := by
  simp [binTailProb_def, not_le.mpr hl]

lemma isProbabilityMeasure_uniformOfFinset_powersetCard {N n : ℕ} (hn : n ≤ N) :
    IsProbabilityMeasure
      (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)) := by
  rw [isProbabilityMeasure_iff, Measure.uniformOfFinset_apply]
  have hne : (((Finset.univ : Finset (Fin N)).powersetCard n).card : ℝ≥0∞) ≠ 0 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self hne (ENNReal.natCast_ne_top _)

private lemma uniformOfFinset_powersetCard_real {N n : ℕ} (hn : n ≤ N)
    (P : Finset (Fin N) → Prop) [DecidablePred P] :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | P A} =
      ((((Finset.univ : Finset (Fin N)).powersetCard n).filter P).card : ℝ) /
        ((N.choose (N - n) : ℕ) : ℝ) := by
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_symm hn]
  congr 3; ext A; simp

private lemma uniformOfFinset_powersetCard_sdiff_union {N n : ℕ} (hn : n ≤ N)
    (P Q₁ Q₂ : Finset (Fin N) → Prop) (h1 : ∀ A, Q₁ A → P A) (h2 : ∀ A, Q₂ A → P A) :
    let μ := Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)
    μ.real {A | P A ∧ ¬ Q₁ A ∧ ¬ Q₂ A} =
      μ.real {A | P A} - μ.real {A | Q₁ A} - μ.real {A | Q₂ A} + μ.real {A | Q₁ A ∧ Q₂ A} := by
  classical
  dsimp only
  let S : Finset (Finset (Fin N)) := Finset.univ.powersetCard n
  have hsub : S.filter Q₁ ∪ S.filter Q₂ ⊆ S.filter P := Finset.union_subset
    (fun A hA ↦ let h := Finset.mem_filter.mp hA; Finset.mem_filter.mpr ⟨h.1, h1 A h.2⟩)
    (fun A hA ↦ let h := Finset.mem_filter.mp hA; Finset.mem_filter.mpr ⟨h.1, h2 A h.2⟩)
  have hdiff : S.filter (fun A ↦ P A ∧ ¬ Q₁ A ∧ ¬ Q₂ A) =
      S.filter P \ (S.filter Q₁ ∪ S.filter Q₂) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hinter : S.filter Q₁ ∩ S.filter Q₂ = S.filter (fun A ↦ Q₁ A ∧ Q₂ A) := by
    ext A; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  have hcu : ((S.filter Q₁ ∪ S.filter Q₂).card : ℝ) + ((S.filter fun A ↦ Q₁ A ∧ Q₂ A).card : ℝ) =
      ((S.filter Q₁).card : ℝ) + ((S.filter Q₂).card : ℝ) := by
    exact_mod_cast (by rw [← hinter, Finset.card_union_add_card_inter])
  have hc : ((S.filter fun A ↦ P A ∧ ¬ Q₁ A ∧ ¬ Q₂ A).card : ℝ) = ((S.filter P).card : ℝ) -
      ((S.filter Q₁).card : ℝ) - ((S.filter Q₂).card : ℝ) +
      ((S.filter fun A ↦ Q₁ A ∧ Q₂ A).card : ℝ) := by
    rw [hdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    linarith
  rw [uniformOfFinset_powersetCard_real hn, hc, add_div, sub_div, sub_div,
    ← uniformOfFinset_powersetCard_real hn P, ← uniformOfFinset_powersetCard_real hn Q₁,
    ← uniformOfFinset_powersetCard_real hn Q₂,
    ← uniformOfFinset_powersetCard_real hn (fun A ↦ Q₁ A ∧ Q₂ A)]

/-- Uniform probability that `A ⊆ Fin N` (`#A = n`) satisfies `∀ b, f b ≤ binCount A b`. -/
theorem uniformOfFinset_powersetCard_binCount_ge {N n : ℕ} (hn : n ≤ N)
    (f : Fin (n + 1) → ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | ∀ b, f b ≤ binCount A b} =
      binTailProb N (N - n) (∑ b : Fin (n + 1), f b) := by
  classical
  rw [uniformOfFinset_powersetCard_real hn, card_powersetCard_filter_binCount_ge hn f,
    binTailProb_def]
  split_ifs <;> simp

private lemma sum_ite_mem_image {r m : ℕ} (B : Fin r → Fin m) (hB : Function.Injective B)
    (s : ℕ) : (∑ b : Fin m, if b ∈ Finset.univ.image B then s else 0) = r * s := by
  have himg : (Finset.univ.image B).card = r := by
    rw [Finset.card_image_of_injective _ hB, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_filter]; simp [himg]

/-- Uniform probability that two disjoint injective tuples `B₁`, `B₂` receive at least `s₁` and
`s₂` balls in every bin. -/
theorem uniformOfFinset_powersetCard_two_tuple_ge {N n r₁ r₂ : ℕ} (hn : n ≤ N)
    {B₁ : Fin r₁ → Fin (n + 1)} {B₂ : Fin r₂ → Fin (n + 1)}
    (hB₁ : Function.Injective B₁) (hB₂ : Function.Injective B₂)
    (hdisj : ∀ (j₁ : Fin r₁) (j₂ : Fin r₂), B₁ j₁ ≠ B₂ j₂) (s₁ s₂ : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) |
          (∀ j : Fin r₁, s₁ ≤ binCount A (B₁ j)) ∧ (∀ j : Fin r₂, s₂ ≤ binCount A (B₂ j))} =
      binTailProb N (N - n) (r₁ * s₁ + r₂ * s₂) := by
  classical
  let f : Fin (n + 1) → ℕ := fun b ↦
    (if b ∈ Finset.univ.image B₁ then s₁ else 0) + (if b ∈ Finset.univ.image B₂ then s₂ else 0)
  have hdis : Disjoint (Finset.univ.image B₁) (Finset.univ.image B₂) := by
    rw [Finset.disjoint_left]; rintro b hb₁ hb₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hb₂; exact hdisj j₁ j₂ h2.symm
  have hset : {A : Finset (Fin N) | (∀ j, s₁ ≤ binCount A (B₁ j)) ∧
      ∀ j, s₂ ≤ binCount A (B₂ j)} = {A | ∀ b, f b ≤ binCount A b} := by
    ext A; simp only [Set.mem_ofPred_eq, f]
    refine ⟨fun ⟨h1, h2⟩ b ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · by_cases hb₁ : b ∈ Finset.univ.image B₁ <;> by_cases hb₂ : b ∈ Finset.univ.image B₂
      · exact False.elim ((Finset.disjoint_left.mp hdis) hb₁ hb₂)
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hb₁; simpa [hb₁, hb₂] using h1 j₁
      · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb₂; simpa [hb₁, hb₂] using h2 j₂
      · simp [hb₁, hb₂]
    · have hb₁ := Finset.mem_image_of_mem B₁ (Finset.mem_univ j)
      simpa [hb₁, Finset.disjoint_left.mp hdis hb₁] using h (B₁ j)
    · have hb₂ := Finset.mem_image_of_mem B₂ (Finset.mem_univ j)
      simpa [hb₂, Finset.disjoint_right.mp hdis hb₂] using h (B₂ j)
  rw [hset, uniformOfFinset_powersetCard_binCount_ge hn f,
    show ∑ b : Fin (n + 1), f b = r₁ * s₁ + r₂ * s₂ by
      rw [Finset.sum_add_distrib, sum_ite_mem_image B₁ hB₁ s₁, sum_ite_mem_image B₂ hB₂ s₂]]

/-- Uniform probability that every bin in an injective `r`-tuple `B` receives at least `s`
balls. -/
theorem uniformOfFinset_powersetCard_tuple_ge {N n r : ℕ} (hn : n ≤ N)
    {B : Fin r → Fin (n + 1)} (hB : Function.Injective B) (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | ∀ j : Fin r, s ≤ binCount A (B j)} =
      binTailProb N (N - n) (r * s) := by
  simpa using uniformOfFinset_powersetCard_two_tuple_ge (r₁ := r) (r₂ := 0) (B₂ := Fin.elim0)
    hn hB (fun j ↦ Fin.elim0 j) (fun _ j ↦ Fin.elim0 j) s 0

/-- Exact `s`-provider probability formula from `main.tex:654` for an injective `r`-tuple `B`. -/
theorem uniformOfFinset_powersetCard_provider {N n r : ℕ} (hn : n ≤ N)
    {B : Fin r → Fin (n + 1)} (hB : Function.Injective B) (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) |
          (∀ j : Fin r, s ≤ binCount A (B j)) ∧ ∃ j : Fin r, binCount A (B j) = s} =
      binTailProb N (N - n) (r * s) - binTailProb N (N - n) (r * (s + 1)) := by
  have hset : {A : Finset (Fin N) |
      (∀ j : Fin r, s ≤ binCount A (B j)) ∧ ∃ j : Fin r, binCount A (B j) = s} =
      {A : Finset (Fin N) | (∀ j : Fin r, s ≤ binCount A (B j)) ∧
        ¬ (∀ j : Fin r, s + 1 ≤ binCount A (B j)) ∧ ¬ False} := by
    ext A; simp only [Set.mem_ofPred_eq, not_false_eq_true, and_true, not_forall, not_le]
    exact ⟨fun ⟨h, j, hj⟩ ↦ ⟨h, j, by omega⟩, fun ⟨h, j, hj⟩ ↦ ⟨h, j, by have := h j; omega⟩⟩
  rw [hset, uniformOfFinset_powersetCard_sdiff_union hn _ _ (fun _ ↦ False)
      (fun _ h j ↦ Nat.le_of_succ_le (h j)) (fun _ h ↦ False.elim h)]
  simp only [Set.ofPred_false, and_false, measureReal_empty, sub_zero, add_zero,
    uniformOfFinset_powersetCard_tuple_ge hn hB s,
    uniformOfFinset_powersetCard_tuple_ge hn hB (s + 1)]

/-- Exact joint `s`-provider probability from `main.tex:674` for disjoint `B₁, B₂`. -/
theorem uniformOfFinset_powersetCard_two_provider {N n r : ℕ} (hn : n ≤ N)
    {B₁ B₂ : Fin r → Fin (n + 1)} (hB₁ : Function.Injective B₁)
    (hB₂ : Function.Injective B₂) (hdisj : ∀ j₁ j₂ : Fin r, B₁ j₁ ≠ B₂ j₂) (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) |
          ((∀ j : Fin r, s ≤ binCount A (B₁ j)) ∧ ∃ j : Fin r, binCount A (B₁ j) = s) ∧
          ((∀ j : Fin r, s ≤ binCount A (B₂ j)) ∧ ∃ j : Fin r, binCount A (B₂ j) = s)} =
      binTailProb N (N - n) (2 * r * s) - 2 * binTailProb N (N - n) (2 * r * s + r) +
        binTailProb N (N - n) (2 * r * s + 2 * r) := by
  let P₀ (A : Finset (Fin N)) := (∀ j, s ≤ binCount A (B₁ j)) ∧ ∀ j, s ≤ binCount A (B₂ j)
  let Q₁ (A : Finset (Fin N)) := (∀ j, s + 1 ≤ binCount A (B₁ j)) ∧ ∀ j, s ≤ binCount A (B₂ j)
  let Q₂ (A : Finset (Fin N)) := (∀ j, s ≤ binCount A (B₁ j)) ∧ ∀ j, s + 1 ≤ binCount A (B₂ j)
  have hset : {A : Finset (Fin N) |
      ((∀ j, s ≤ binCount A (B₁ j)) ∧ ∃ j, binCount A (B₁ j) = s) ∧
      ((∀ j, s ≤ binCount A (B₂ j)) ∧ ∃ j, binCount A (B₂ j) = s)} =
      {A | P₀ A ∧ ¬ Q₁ A ∧ ¬ Q₂ A} := by
    ext A; simp only [Set.mem_ofPred_eq, P₀, Q₁, Q₂]
    refine ⟨fun ⟨⟨h1, j₁, hj₁⟩, ⟨h2, j₂, hj₂⟩⟩ ↦ ⟨⟨h1, h2⟩,
        fun ⟨h, _⟩ ↦ absurd (hj₁ ▸ h j₁) (Nat.not_succ_le_self s),
        fun ⟨_, h⟩ ↦ absurd (hj₂ ▸ h j₂) (Nat.not_succ_le_self s)⟩,
      fun ⟨⟨h1, h2⟩, hn₁, hn₂⟩ ↦ ⟨⟨h1, by_contra fun h ↦ by
          push Not at h; exact hn₁ ⟨fun j ↦ Nat.lt_of_le_of_ne (h1 j) (Ne.symm (h j)), h2⟩⟩,
        ⟨h2, by_contra fun h ↦ by
          push Not at h; exact hn₂ ⟨h1, fun j ↦ Nat.lt_of_le_of_ne (h2 j) (Ne.symm (h j))⟩⟩⟩⟩
  have hand : {A : Finset (Fin N) | Q₁ A ∧ Q₂ A} = {A : Finset (Fin N) |
      (∀ j, s + 1 ≤ binCount A (B₁ j)) ∧ ∀ j, s + 1 ≤ binCount A (B₂ j)} := by
    ext A; simp only [Set.mem_ofPred_eq, Q₁, Q₂]
    exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨h1, fun j ↦ Nat.le_of_succ_le (h2 j)⟩, ⟨fun j ↦ Nat.le_of_succ_le (h1 j), h2⟩⟩⟩
  rw [hset, uniformOfFinset_powersetCard_sdiff_union hn P₀ Q₁ Q₂
      (fun _ ⟨h1, h2⟩ ↦ ⟨fun j ↦ Nat.le_of_succ_le (h1 j), h2⟩)
      (fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ Nat.le_of_succ_le (h2 j)⟩),
    hand, uniformOfFinset_powersetCard_two_tuple_ge hn hB₁ hB₂ hdisj s s,
    uniformOfFinset_powersetCard_two_tuple_ge hn hB₁ hB₂ hdisj (s + 1) s,
    uniformOfFinset_powersetCard_two_tuple_ge hn hB₁ hB₂ hdisj s (s + 1),
    uniformOfFinset_powersetCard_two_tuple_ge hn hB₁ hB₂ hdisj (s + 1) (s + 1),
    show r * s + r * s = 2 * r * s by ring, show r * (s + 1) + r * s = 2 * r * s + r by ring,
    show r * s + r * (s + 1) = 2 * r * s + r by ring,
    show r * (s + 1) + r * (s + 1) = 2 * r * s + 2 * r by ring]; ring

end UniformSubsetProb

/-! ### 3. Deterministic Twin Extension for `insertLastLetterWord` -/

section TwinExtension

/-- Bin index in `Fin (n + 1)` immediately to the right of `F.emb j ℓ`. -/
def binIdx {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v)
    (j : Fin r) (ℓ : Fin m₀) : Fin (n + 1) :=
  ⟨(F.emb j ℓ).val + 1, Nat.succ_lt_succ (F.emb j ℓ).isLt⟩

@[simp] lemma val_binIdx {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v)
    (j : Fin r) (ℓ : Fin m₀) : (binIdx F j ℓ).val = (F.emb j ℓ).val + 1 := by rfl

lemma binIdx_ne_zero {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v)
    (j : Fin r) (ℓ : Fin m₀) : binIdx F j ℓ ≠ 0 :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv

/-- All `r * m₀` bin indices `binIdx F j ℓ` are pairwise distinct. -/
theorem binIdx_injective {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v) :
    Function.Injective fun p : Fin r × Fin m₀ ↦ binIdx F p.1 p.2 := by
  rintro ⟨j₁, ℓ₁⟩ ⟨j₂, ℓ₂⟩ h
  have hemb : F.emb j₁ ℓ₁ = F.emb j₂ ℓ₂ :=
    Fin.ext (by have := congrArg Fin.val h; simp only [val_binIdx] at this; omega)
  by_cases hj : j₁ = j₂
  · subst hj; exact Prod.ext rfl ((F.emb j₁).injective hemb)
  · exact False.elim (F.emb_ne hj ℓ₁ ℓ₂ hemb)

lemma binIdx_injective_fst {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v)
    (ℓ : Fin m₀) : Function.Injective fun j : Fin r ↦ binIdx F j ℓ := fun j₁ j₂ h ↦
  (Prod.ext_iff.mp (@binIdx_injective _ _ _ _ _ F (j₁, ℓ) (j₂, ℓ) h)).1

lemma binIdx_ne_of_ne_snd {α : Type*} {n r m₀ : ℕ} {v : Fin n → α} (F : IsRTwinFamily r m₀ v)
    {ℓ₁ ℓ₂ : Fin m₀} (hℓ : ℓ₁ ≠ ℓ₂) (j₁ j₂ : Fin r) : binIdx F j₁ ℓ₁ ≠ binIdx F j₂ ℓ₂ :=
  fun h ↦ hℓ (Prod.ext_iff.mp (@binIdx_injective _ _ _ _ _ F (j₁, ℓ₁) (j₂, ℓ₂) h)).2

/-- Minimum ball count across the `r` bins `binIdx F j ℓ` (`j : Fin r`), `0` when `r = 0`. -/
def minBinCount {α : Type*} {N n r m₀ : ℕ} {v : Fin n → α} (A : Finset (Fin N))
    (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) : ℕ :=
  if hr : (Finset.univ : Finset (Fin r)).Nonempty then
    Finset.univ.inf' hr fun j : Fin r ↦ binCount A (binIdx F j ℓ)
  else 0

lemma minBinCount_eq_inf' {α : Type*} {N n r m₀ : ℕ} {v : Fin n → α} (hr : 1 ≤ r)
    (A : Finset (Fin N)) (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) :
    minBinCount A F ℓ = Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      fun j : Fin r ↦ binCount A (binIdx F j ℓ) := by
  rw [minBinCount]; split_ifs with h <;> [rfl; exact absurd ⟨⟨0, hr⟩, Finset.mem_univ _⟩ h]

lemma minBinCount_le {α : Type*} {N n r m₀ : ℕ} {v : Fin n → α} (A : Finset (Fin N))
    (F : IsRTwinFamily r m₀ v) (j : Fin r) (ℓ : Fin m₀) :
    minBinCount A F ℓ ≤ binCount A (binIdx F j ℓ) := by
  rw [minBinCount_eq_inf' (Fin.pos j)]; exact Finset.inf'_le _ (Finset.mem_univ j)

lemma le_minBinCount_iff {α : Type*} {N n r m₀ : ℕ} {v : Fin n → α} (hr : 1 ≤ r)
    (A : Finset (Fin N)) (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) (s : ℕ) :
    s ≤ minBinCount A F ℓ ↔ ∀ j : Fin r, s ≤ binCount A (binIdx F j ℓ) := by
  rw [minBinCount_eq_inf' hr]
  exact (Finset.le_inf'_iff (s := (Finset.univ : Finset (Fin r))) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    _).trans (by simp)

lemma minBinCount_eq_iff {α : Type*} {N n r m₀ : ℕ} {v : Fin n → α} (hr : 1 ≤ r)
    (A : Finset (Fin N)) (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) (s : ℕ) :
    minBinCount A F ℓ = s ↔ (∀ j : Fin r, s ≤ binCount A (binIdx F j ℓ)) ∧
      ∃ j : Fin r, binCount A (binIdx F j ℓ) = s := by
  refine ⟨?_, fun ⟨hge, j, hj⟩ ↦ le_antisymm (hj ▸ minBinCount_le A F j ℓ)
    ((le_minBinCount_iff hr A F ℓ s).mpr hge)⟩
  rintro rfl
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    fun j : Fin r ↦ binCount A (binIdx F j ℓ)
  exact ⟨fun j' ↦ minBinCount_le A F j' ℓ, j, by rw [minBinCount_eq_inf' hr, hj]⟩

/-- Exact probability that `s ≤ minBinCount A F ℓ` for a uniform `n`-element subset `A`. -/
theorem uniformOfFinset_powersetCard_s_le_minBinCount {α : Type*} {N n r m₀ : ℕ} (hn : n ≤ N)
    (hr : 1 ≤ r) {v : Fin n → α} (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | s ≤ minBinCount A F ℓ} = binTailProb N (N - n) (r * s) := by
  convert uniformOfFinset_powersetCard_tuple_ge hn (binIdx_injective_fst F ℓ) s using 2
  ext A; exact le_minBinCount_iff hr A F ℓ s

/-- Exact probability that position `ℓ` is an `s`-provider (`minBinCount A F ℓ = s`). -/
theorem uniformOfFinset_powersetCard_minBinCount_eq {α : Type*} {N n r m₀ : ℕ} (hn : n ≤ N)
    (hr : 1 ≤ r) {v : Fin n → α} (F : IsRTwinFamily r m₀ v) (ℓ : Fin m₀) (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | minBinCount A F ℓ = s} =
      binTailProb N (N - n) (r * s) - binTailProb N (N - n) (r * (s + 1)) := by
  convert uniformOfFinset_powersetCard_provider hn (binIdx_injective_fst F ℓ) s using 2
  ext A; exact minBinCount_eq_iff hr A F ℓ s

/-- Exact probability that `s₁ ≤ minBinCount A F ℓ₁` and `s₂ ≤ minBinCount A F ℓ₂` (`ℓ₁ ≠ ℓ₂`). -/
theorem uniformOfFinset_powersetCard_two_s_le_minBinCount {α : Type*} {N n r m₀ : ℕ} (hn : n ≤ N)
    (hr : 1 ≤ r) {v : Fin n → α} (F : IsRTwinFamily r m₀ v) {ℓ₁ ℓ₂ : Fin m₀} (hℓ : ℓ₁ ≠ ℓ₂)
    (s₁ s₂ : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | s₁ ≤ minBinCount A F ℓ₁ ∧ s₂ ≤ minBinCount A F ℓ₂} =
      binTailProb N (N - n) (r * s₁ + r * s₂) := by
  convert uniformOfFinset_powersetCard_two_tuple_ge hn (binIdx_injective_fst F ℓ₁)
    (binIdx_injective_fst F ℓ₂) (binIdx_ne_of_ne_snd F hℓ) s₁ s₂ using 2
  ext A; simp only [Set.mem_ofPred_eq, le_minBinCount_iff hr]

/-- Exact joint `s`-provider probability for two distinct positions `ℓ₁ ≠ ℓ₂`. -/
theorem uniformOfFinset_powersetCard_two_minBinCount_eq {α : Type*} {N n r m₀ : ℕ} (hn : n ≤ N)
    (hr : 1 ≤ r) {v : Fin n → α} (F : IsRTwinFamily r m₀ v) {ℓ₁ ℓ₂ : Fin m₀} (hℓ : ℓ₁ ≠ ℓ₂)
    (s : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | minBinCount A F ℓ₁ = s ∧ minBinCount A F ℓ₂ = s} =
      binTailProb N (N - n) (2 * r * s) - 2 * binTailProb N (N - n) (2 * r * s + r) +
        binTailProb N (N - n) (2 * r * s + 2 * r) := by
  convert uniformOfFinset_powersetCard_two_provider hn (binIdx_injective_fst F ℓ₁)
    (binIdx_injective_fst F ℓ₂) (binIdx_ne_of_ne_snd F hℓ) s using 2
  ext A; simp only [Set.mem_ofPred_eq, minBinCount_eq_iff hr]

private lemma insertLastLetterWord_orderEmbOfFin {N n k : ℕ} {A : Finset (Fin N)}
    (hA : A.card = n) (v : Fin n → Fin k) (i : Fin n) :
    insertLastLetterWord A v (A.orderEmbOfFin hA i) = (v i).castSucc := by
  have hemem := Finset.orderEmbOfFin_mem A hA i
  rw [insertLastLetterWord_apply_of_card hA, dite_eq_left hemem,
    show (A.orderIsoOfFin hA).symm ⟨A.orderEmbOfFin hA i, hemem⟩ = i from
      (A.orderIsoOfFin hA).injective (by ext; simp)]

private lemma insertLastLetterWord_notMem {N n k : ℕ} {A : Finset (Fin N)} (hA : A.card = n)
    (v : Fin n → Fin k) {x : Fin N} (hx : x ∉ A) :
    insertLastLetterWord A v x = Fin.last k := by
  rw [insertLastLetterWord_apply_of_card hA, dite_eq_right hx]

private lemma finSigmaFinEquiv_prefix_eq_sum_range {m₀ : ℕ} (L : Fin m₀ → ℕ) (i : Fin m₀) :
    ∑ t : Fin i.val, L (Fin.castLE i.isLt.le t) =
      ∑ d ∈ Finset.range i.val, if h : d < m₀ then L ⟨d, h⟩ else 0 :=
  Finset.sum_bij (fun (t : Fin i.val) _ ↦ t.val) (fun t _ ↦ Finset.mem_range.mpr t.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun d hd ↦ ⟨⟨d, Finset.mem_range.mp hd⟩, Finset.mem_univ _, rfl⟩)
    (fun t _ ↦ by simp only [Fin.castLE, dite_eq_left (lt_of_lt_of_le t.isLt i.isLt.le)])

private lemma finSigmaFinEquiv_symm_lex {m₀ : ℕ} {L : Fin m₀ → ℕ}
    {a b : Fin (∑ i : Fin m₀, L i)} (hab : a < b) :
    (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1 ∨
      ((finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 ∧
        ((finSigmaFinEquiv.symm a).2 : ℕ) < ((finSigmaFinEquiv.symm b).2 : ℕ)) := by
  rcases hp : finSigmaFinEquiv.symm a with ⟨i₁, u₁⟩
  rcases hq : finSigmaFinEquiv.symm b with ⟨i₂, u₂⟩
  have ha := (Equiv.symm_apply_eq finSigmaFinEquiv).mp hp
  have hb := (Equiv.symm_apply_eq finSigmaFinEquiv).mp hq
  rcases lt_trichotomy i₁ i₂ with hij | rfl | hji
  · exact Or.inl hij
  · refine Or.inr ⟨rfl, by_contra fun hnot ↦ absurd hab (not_lt.mpr ?_)⟩
    change (b : ℕ) ≤ (a : ℕ); rw [ha, hb, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply,
      finSigmaFinEquiv_prefix_eq_sum_range L i₁]; exact Nat.add_le_add_left (not_lt.mp hnot) _
  · have hlt : (b : ℕ) < (a : ℕ) := by
      rw [ha, hb, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply,
        finSigmaFinEquiv_prefix_eq_sum_range L i₂, finSigmaFinEquiv_prefix_eq_sum_range L i₁]
      set f : ℕ → ℕ := fun d ↦ if h : d < m₀ then L ⟨d, h⟩ else 0
      have hlt1 : (∑ d ∈ Finset.range i₂.val, f d) + u₂.val <
          ∑ d ∈ Finset.range (i₂.val + 1), f d := by
        rw [Finset.sum_range_succ]; exact Nat.add_lt_add_left (by simp [f, i₂.isLt]) _
      exact lt_of_lt_of_le hlt1 ((Finset.sum_le_sum_of_subset (f := f)
        (Finset.range_mono hji)).trans (Nat.le_add_right _ _))
    exact absurd hab (not_lt.mpr hlt.le)

private lemma bin_between_orderEmb {N n : ℕ} {A : Finset (Fin N)} (hA : A.card = n)
    (p : Fin n) {x : Fin N} (hxA : x ∉ A) (hcard : (A.filter (· < x)).card = p.val + 1) :
    A.orderEmbOfFin hA p < x ∧ ∀ {q : Fin n}, p < q → x < A.orderEmbOfFin hA q :=
  ⟨lt_of_le_of_ne (not_lt.mp fun h ↦ by
      rw [lt_orderEmbOfFin_iff_card_filter_le hA hxA p, hcard] at h; omega)
    (fun h ↦ hxA (h.symm ▸ Finset.orderEmbOfFin_mem A hA p)),
   fun hpq ↦ by rw [lt_orderEmbOfFin_iff_card_filter_le hA hxA _, hcard]; exact hpq⟩

/-- Deterministic twin extension (`insertLastLetterWord`): inserting `cap ℓ ≤ minBinCount A F ℓ`
balls into each bin `binIdx F j ℓ` yields `r`-twins of length `m₀ + ∑ ℓ, cap ℓ`. -/
theorem hasRTwins_insertLastLetterWord_of_minBinCount {N n k r m₀ : ℕ}
    {v : Fin n → Fin k} (F : IsRTwinFamily r m₀ v) {A : Finset (Fin N)} (hA : A.card = n)
    (cap : Fin m₀ → ℕ) (hcap : ∀ ℓ : Fin m₀, cap ℓ ≤ minBinCount A F ℓ) :
    HasRTwins r (m₀ + ∑ ℓ : Fin m₀, cap ℓ) (insertLastLetterWord A v) := by
  classical
  let e := A.orderEmbOfFin hA
  let binSet (b : Fin (n + 1)) :=
    (Finset.univ : Finset (Fin N)).filter fun x ↦ x ∉ A ∧ (A.filter (· < x)).card = b.val
  have hbin_le : ∀ j ℓ, cap ℓ ≤ (binSet (binIdx F j ℓ)).card :=
    fun j ℓ ↦ (hcap ℓ).trans (minBinCount_le A F j ℓ)
  let L : Fin m₀ → ℕ := fun ℓ ↦ 1 + cap ℓ
  have hsumL : ∑ ℓ : Fin m₀, L ℓ = m₀ + ∑ ℓ : Fin m₀, cap ℓ := by
    simp [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  let idxEquiv := (finCongr hsumL.symm).trans (finSigmaFinEquiv (n := L)).symm
  let posMap (j : Fin r) (p : (ℓ : Fin m₀) × Fin (L ℓ)) : Fin N :=
    if hu : p.2.val = 0 then e (F.emb j p.1)
    else (binSet (binIdx F j p.1)).orderEmbOfCardLe (hbin_le j p.1)
      ⟨p.2.val - 1, by have := p.2.isLt; dsimp [L] at this; omega⟩
  have hmemA : ∀ j ℓ (u : Fin (L ℓ)), u.val = 0 → posMap j ⟨ℓ, u⟩ ∈ A := fun j ℓ u hu ↦ by
    simp only [posMap, dite_eq_left hu]; exact Finset.orderEmbOfFin_mem A hA (F.emb j ℓ)
  have hmemBin : ∀ j ℓ (u : Fin (L ℓ)) (hu : u.val ≠ 0),
      posMap j ⟨ℓ, u⟩ ∈ binSet (binIdx F j ℓ) := fun j ℓ u hu ↦ by
    simp only [posMap, dite_eq_right hu]; exact Finset.orderEmbOfCardLe_mem _ _ _
  have hbetween : ∀ (j : Fin r) {ℓ₁ ℓ₂ : Fin m₀}, ℓ₁ < ℓ₂ → ∀ u : Fin (L ℓ₁),
      posMap j ⟨ℓ₁, u⟩ < e (F.emb j ℓ₂) := fun j ℓ₁ ℓ₂ hℓ u ↦ by
    by_cases hu : u.val = 0
    · simp only [posMap, dite_eq_left hu]; exact e.strictMono ((F.emb j).strictMono hℓ)
    · have hm := Finset.mem_filter.mp (hmemBin j ℓ₁ u hu)
      exact (bin_between_orderEmb hA (F.emb j ℓ₁) hm.2.1 hm.2.2).2 ((F.emb j).strictMono hℓ)
  have hge : ∀ (j : Fin r) (ℓ : Fin m₀) (u : Fin (L ℓ)), e (F.emb j ℓ) ≤ posMap j ⟨ℓ, u⟩ :=
    fun j ℓ u ↦ by
      by_cases hu : u.val = 0
      · simp only [posMap, dite_eq_left hu, le_rfl]
      · have hm := Finset.mem_filter.mp (hmemBin j ℓ u hu)
        exact (bin_between_orderEmb hA (F.emb j ℓ) hm.2.1 hm.2.2).1.le
  have hmono : ∀ j : Fin r, StrictMono (fun t ↦ posMap j (idxEquiv t)) := fun j t₁ t₂ ht ↦ by
    have hlex := finSigmaFinEquiv_symm_lex (show finCongr hsumL.symm t₁ < finCongr hsumL.symm t₂
      from ht)
    change (idxEquiv t₁).1 < (idxEquiv t₂).1 ∨ ((idxEquiv t₁).1 = (idxEquiv t₂).1 ∧
      ((idxEquiv t₁).2 : ℕ) < ((idxEquiv t₂).2 : ℕ)) at hlex
    rcases hp₁ : idxEquiv t₁ with ⟨ℓ₁, u₁⟩; rcases hp₂ : idxEquiv t₂ with ⟨ℓ₂, u₂⟩
    dsimp only; rw [hp₁, hp₂] at hlex ⊢; dsimp only at hlex
    rcases hlex with hℓ | ⟨rfl, hu⟩
    · exact lt_of_lt_of_le (hbetween j hℓ u₁) (hge j ℓ₂ u₂)
    · by_cases hu₁ : u₁.val = 0
      · have hm := Finset.mem_filter.mp (hmemBin j ℓ₁ u₂ (by omega))
        simp only [posMap, dite_eq_left hu₁]
        exact (bin_between_orderEmb hA (F.emb j ℓ₁) hm.2.1 hm.2.2).1
      · have hu₂ : u₂.val ≠ 0 := by omega
        simp only [posMap, dite_eq_right hu₁, dite_eq_right hu₂]
        exact ((binSet (binIdx F j ℓ₁)).orderEmbOfCardLe (hbin_le j ℓ₁)).strictMono
          (Fin.mk_lt_mk.mpr (by omega))
  rw [hasRTwins_def]
  refine ⟨{ emb := fun j ↦ OrderEmbedding.ofStrictMono (fun t ↦ posMap j (idxEquiv t)) (hmono j)
            disjoint := fun j₁ j₂ hj ↦ ?_, agree := fun j₁ j₂ t ↦ ?_ }⟩
  · dsimp only; rw [Set.disjoint_left]; rintro x ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    simp only [OrderEmbedding.coe_ofStrictMono] at ht₂
    rcases hp₁ : idxEquiv t₁ with ⟨ℓ₁, u₁⟩; rcases hp₂ : idxEquiv t₂ with ⟨ℓ₂, u₂⟩
    rw [hp₁, hp₂] at ht₂
    by_cases hu₁ : u₁.val = 0 <;> by_cases hu₂ : u₂.val = 0
    · simp only [posMap, dite_eq_left hu₁, dite_eq_left hu₂] at ht₂
      exact F.emb_ne hj ℓ₁ ℓ₂ (e.injective ht₂.symm)
    · exact (Finset.mem_filter.mp (hmemBin j₂ ℓ₂ u₂ hu₂)).2.1 (ht₂ ▸ hmemA j₁ ℓ₁ u₁ hu₁)
    · exact (Finset.mem_filter.mp (hmemBin j₁ ℓ₁ u₁ hu₁)).2.1 (ht₂.symm ▸ hmemA j₂ ℓ₂ u₂ hu₂)
    · have hm₁ := Finset.mem_filter.mp (hmemBin j₁ ℓ₁ u₁ hu₁)
      have hm₂ := Finset.mem_filter.mp (hmemBin j₂ ℓ₂ u₂ hu₂)
      exact hj (Prod.ext_iff.mp (@binIdx_injective _ _ _ _ _ F (j₁, ℓ₁) (j₂, ℓ₂)
        (Fin.ext (hm₁.2.2.symm.trans (by rw [← ht₂]; exact hm₂.2.2))))).1
  · simp only [OrderEmbedding.coe_ofStrictMono]
    rcases idxEquiv t with ⟨ℓ, u⟩
    by_cases hu : u.val = 0
    · simp only [posMap, dite_eq_left hu]
      rw [insertLastLetterWord_orderEmbOfFin hA v (F.emb j₁ ℓ),
        insertLastLetterWord_orderEmbOfFin hA v (F.emb j₂ ℓ), F.agree j₁ j₂ ℓ]
    · rw [insertLastLetterWord_notMem hA v (Finset.mem_filter.mp (hmemBin j₁ ℓ u hu)).2.1,
        insertLastLetterWord_notMem hA v (Finset.mem_filter.mp (hmemBin j₂ ℓ u hu)).2.1]

/-- Full `minBinCount` lower bound on `maxTwinLen r (insertLastLetterWord A v)`. -/
theorem le_maxTwinLen_insertLastLetterWord_minBinCount {N n k r m₀ : ℕ} (hr : 1 ≤ r)
    {v : Fin n → Fin k} (F : IsRTwinFamily r m₀ v) {A : Finset (Fin N)} (hA : A.card = n) :
    m₀ + ∑ ℓ : Fin m₀, minBinCount A F ℓ ≤ maxTwinLen r (insertLastLetterWord A v) :=
  le_maxTwinLen hr
    (hasRTwins_insertLastLetterWord_of_minBinCount F hA (minBinCount A F) fun _ ↦ le_rfl)

/-- Lower bound for Lemma 3.4: summing `s * (# of s-providers)`. -/
theorem le_maxTwinLen_insertLastLetterWord_sum_providers {N n k r m₀ : ℕ} (hr : 1 ≤ r)
    {v : Fin n → Fin k} (F : IsRTwinFamily r m₀ v) {A : Finset (Fin N)} (hA : A.card = n)
    (S_cap : ℕ) :
    m₀ + ∑ s ∈ Finset.Icc 1 S_cap,
        s * (Finset.univ.filter fun ℓ : Fin m₀ ↦ minBinCount A F ℓ = s).card ≤
      maxTwinLen r (insertLastLetterWord A v) := by
  let fib (s : ℕ) := Finset.univ.filter fun ℓ : Fin m₀ ↦ minBinCount A F ℓ = s
  have hdisj : (Finset.Icc 1 S_cap : Set ℕ).PairwiseDisjoint fib := fun s₁ _ s₂ _ hne ↦
    Finset.disjoint_left.mpr fun ℓ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hle : ∑ s ∈ Finset.Icc 1 S_cap, s * (fib s).card ≤ ∑ ℓ : Fin m₀, minBinCount A F ℓ :=
    calc ∑ s ∈ Finset.Icc 1 S_cap, s * (fib s).card
        = ∑ s ∈ Finset.Icc 1 S_cap, ∑ ℓ ∈ fib s, minBinCount A F ℓ :=
          Finset.sum_congr rfl fun s _ ↦ (mul_comm _ _).trans
            (Finset.sum_const_nat fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2).symm
      _ = ∑ ℓ ∈ (Finset.Icc 1 S_cap).biUnion fib, minBinCount A F ℓ :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ℓ : Fin m₀, minBinCount A F ℓ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (Nat.add_le_add_left hle m₀).trans
    (le_maxTwinLen_insertLastLetterWord_minBinCount hr F hA)

/-- Lower bound for Remark 3.6: counting `r`-tuples with all bins nonempty. -/
theorem le_maxTwinLen_insertLastLetterWord_nonempty {N n k r m₀ : ℕ} (hr : 1 ≤ r)
    {v : Fin n → Fin k} (F : IsRTwinFamily r m₀ v) {A : Finset (Fin N)} (hA : A.card = n) :
    m₀ + (Finset.univ.filter fun ℓ : Fin m₀ ↦ 1 ≤ minBinCount A F ℓ).card ≤
      maxTwinLen r (insertLastLetterWord A v) := by
  have hle : (Finset.univ.filter fun ℓ : Fin m₀ ↦ 1 ≤ minBinCount A F ℓ).card ≤
      ∑ ℓ : Fin m₀, minBinCount A F ℓ := by
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  exact (Nat.add_le_add_left hle m₀).trans
    (le_maxTwinLen_insertLastLetterWord_minBinCount hr F hA)

end TwinExtension

end Papers.arxiv_2112_14197
