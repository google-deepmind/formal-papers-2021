module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, K. V. Krishna, "On the
   Representation Number of Bipartite Graphs", arXiv:2109.03458 (v1),
   https://arxiv.org/abs/2109.03458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import Papers.arxiv_2109_03458.Algorithm

/-!
# Computable Degree-Bucket Relabeling Algorithm

Formalizes the computable $O(mn)$ relabeling algorithm from Section 3.1 (Remark 4) and Section 3.2
of `main.tex` (`arXiv:2109.03458v1`).

Unlike the noncomputable specification `relabelingPerms` over abstract `[Fintype V]` partitions in
`Algorithm.lean` (which relies on `Finset.toList` and `Classical.choose`), this module defines:

1. **Computable input carrier and encoding**: `BipartiteGraphInput`, `toSimpleGraph`,
   `ofSimpleGraph`, `toSimpleGraph_ofSimpleGraph`, and `encodeBipartiteInput`.
2. **Computable degree-bucket relabeling algorithm**: `fastRelabelingPerms`, `fastRelabelingWord`,
   `computableRelabelingPerms`, and `computableRelabelingWord`, replacing `Classical.choose` with
   `List.find?` and $O(n \log n)$ `List.mergeSort` with $O(mn)$ degree-bucket scanning.
3. **Exact correctness and length bounds**: `computableRelabelingPerms_isPermWord`,
   `computableRelabelingWord_represents`, `computableRelabelingPerms_isPermKRepresentable`,
   `computableRelabelingPerms_length_le_max`, `computableRelabelingPerms_length_le`, and
   `fastRelabelingPerms_length_le_max_sub_add`.
-/

public section

namespace Papers.arxiv_2109_03458

/-! ### 1. Computable Bipartite Graph Input and Encoding -/

section InputCarrier

/-- Computable bipartite graph input consisting of part sizes `m, n : ℕ` and row-major
biadjacency bit-list `adjBits : List Bool` (entry `i * n + j` records whether `i < m` is adjacent
to `m + j`). -/
@[ext]
structure BipartiteGraphInput where
  /-- Cardinality of the left part $V_1$. -/
  m : ℕ
  /-- Cardinality of the right part $V_2$. -/
  n : ℕ
  /-- Row-major biadjacency bits of length at least `m * n`. -/
  adjBits : List Bool
  deriving DecidableEq

/-- Lookup of the biadjacency entry `(i, j)` in `I.adjBits`, defaulting to `false` out of
bounds. -/
@[expose] def BipartiteGraphInput.adjBit (I : BipartiteGraphInput) (i j : ℕ) : Bool :=
  I.adjBits.getD (i * I.n + j) false

/-- Definitional equality for `BipartiteGraphInput.adjBit`. -/
theorem BipartiteGraphInput.adjBit_def (I : BipartiteGraphInput) (i j : ℕ) :
    I.adjBit i j = I.adjBits.getD (i * I.n + j) false := rfl

/-- Simple graph on `Fin (I.m + I.n)` associated with `I : BipartiteGraphInput`, with edges between
`u < I.m` and `I.m ≤ v` determined by `I.adjBit u.1 (v.1 - I.m)`. -/
@[expose] def BipartiteGraphInput.toSimpleGraph (I : BipartiteGraphInput) :
    SimpleGraph (Fin (I.m + I.n)) where
  Adj u v :=
    (u.1 < I.m ∧ I.m ≤ v.1 ∧ I.adjBit u.1 (v.1 - I.m) = true) ∨
    (v.1 < I.m ∧ I.m ≤ u.1 ∧ I.adjBit v.1 (u.1 - I.m) = true)
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

/-- Computable decidable adjacency instance for `I.toSimpleGraph`. -/
instance instDecidableRelBipartiteGraphInputAdj (I : BipartiteGraphInput) :
    DecidableRel I.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 < I.m ∧ I.m ≤ v.1 ∧ I.adjBit u.1 (v.1 - I.m) = true) ∨
     (v.1 < I.m ∧ I.m ≤ u.1 ∧ I.adjBit v.1 (u.1 - I.m) = true)))

/-- `I.toSimpleGraph` is bipartite with left part `{i | i.1 < I.m}` and right part
`{j | I.m ≤ j.1}`. -/
theorem BipartiteGraphInput.toSimpleGraph_isBipartiteWith (I : BipartiteGraphInput) :
    I.toSimpleGraph.IsBipartiteWith
      {i : Fin (I.m + I.n) | i.1 < I.m} {j : Fin (I.m + I.n) | I.m ≤ j.1} where
  disjoint := Set.disjoint_left.mpr fun _ (hi : _ < I.m) (hj : I.m ≤ _) ↦ by omega
  mem_of_adj _ _ h := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

/-- Extract a computable `BipartiteGraphInput` from any `SimpleGraph (Fin (m + n))` with decidable
adjacency. -/
@[expose] def BipartiteGraphInput.ofSimpleGraph (m n : ℕ) (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj] : BipartiteGraphInput where
  m := m
  n := n
  adjBits := (List.range m).flatMap fun i ↦
    (List.range n).map fun j ↦
      if hi : i < m then
        if hj : j < n then decide (G.Adj ⟨i, by omega⟩ ⟨m + j, by omega⟩)
        else false
      else false

private lemma adjBit_ofSimpleGraph (m n : ℕ) (G : SimpleGraph (Fin (m + n))) [DecidableRel G.Adj]
    {i j : ℕ} (hi : i < m) (hj : j < n) :
    (BipartiteGraphInput.ofSimpleGraph m n G).adjBit i j =
      decide (G.Adj ⟨i, by omega⟩ ⟨m + j, by omega⟩) := by
  let f : ℕ → List Bool := fun a ↦ (List.range n).map fun b ↦
    if ha : a < m then
      if hb : b < n then decide (G.Adj ⟨a, by omega⟩ ⟨m + b, by omega⟩) else false
    else false
  have hlen : ∀ a, (f a).length = n := fun a ↦ by simp [f]
  have hget : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length), j < n →
      (L.flatMap f).getD (k * n + j) false = (f (L[k]'hk)).getD j false := by
    intro L
    induction L with
    | nil => intro k hk; cases hk
    | cons a as ih =>
      intro k hk hj'
      cases k with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hj'),
          ← List.getD_eq_getElem?_getD]
      | succ k' =>
        simp only [List.flatMap_cons, List.length_cons] at hk ⊢
        have hidx : (k' + 1) * n + j = (f a).length + (k' * n + j) := by
          rw [hlen, Nat.succ_mul]; omega
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD]
        exact ih k' (by omega) hj'
  have hi_len : i < (List.range m).length := by simpa using hi
  change ((List.range m).flatMap f).getD (i * n + j) false = _
  rw [hget (List.range m) i hi_len hj, List.getElem_range]
  simp [f, hi, hj]

/-- Whenever `G : SimpleGraph (Fin (m + n))` is bipartite between `{i | i.1 < m}` and
`{j | m ≤ j.1}`, converting `G` to `BipartiteGraphInput` and back recovers `G`. -/
theorem BipartiteGraphInput.toSimpleGraph_ofSimpleGraph {m n : ℕ}
    (G : SimpleGraph (Fin (m + n))) [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1}) :
    (BipartiteGraphInput.ofSimpleGraph m n G).toSimpleGraph = G := by
  ext u v
  simp only [BipartiteGraphInput.toSimpleGraph, BipartiteGraphInput.ofSimpleGraph]
  constructor
  · rintro (⟨hu, hv, hadj⟩ | ⟨hv, hu, hadj⟩)
    · have hbit : (BipartiteGraphInput.ofSimpleGraph m n G).adjBit u.1 (v.1 - m) = true := hadj
      have hvlt : v.1 < m + n := v.isLt
      rw [adjBit_ofSimpleGraph m n G hu (by omega), decide_eq_true_eq] at hbit
      have huv : (⟨m + (v.1 - m), by omega⟩ : Fin (m + n)) = v :=
        Fin.ext (by dsimp only; omega)
      have huu : (⟨u.1, by omega⟩ : Fin (m + n)) = u := Fin.ext rfl
      rwa [huu, huv] at hbit
    · have hbit : (BipartiteGraphInput.ofSimpleGraph m n G).adjBit v.1 (u.1 - m) = true := hadj
      have hult : u.1 < m + n := u.isLt
      rw [adjBit_ofSimpleGraph m n G hv (by omega), decide_eq_true_eq] at hbit
      have hvu : (⟨m + (u.1 - m), by omega⟩ : Fin (m + n)) = u :=
        Fin.ext (by dsimp only; omega)
      have hvv : (⟨v.1, by omega⟩ : Fin (m + n)) = v := Fin.ext rfl
      rw [hvv, hvu] at hbit
      exact hbit.symm
  · intro huv
    rcases hbip.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : u.1 < m := hu
      have hv' : m ≤ v.1 := hv
      left
      refine ⟨hu', hv', ?_⟩
      change (BipartiteGraphInput.ofSimpleGraph m n G).adjBit u.1 (v.1 - m) = true
      have hvlt : v.1 < m + n := v.isLt
      rw [adjBit_ofSimpleGraph m n G hu' (by omega), decide_eq_true_eq]
      have huu : (⟨u.1, by omega⟩ : Fin (m + n)) = u := Fin.ext rfl
      have hvv : (⟨m + (v.1 - m), by omega⟩ : Fin (m + n)) = v :=
        Fin.ext (by dsimp only; omega)
      rwa [huu, hvv]
    · have hu' : m ≤ u.1 := hu
      have hv' : v.1 < m := hv
      right
      refine ⟨hv', hu', ?_⟩
      change (BipartiteGraphInput.ofSimpleGraph m n G).adjBit v.1 (u.1 - m) = true
      have hult : u.1 < m + n := u.isLt
      rw [adjBit_ofSimpleGraph m n G hv' (by omega), decide_eq_true_eq]
      have hvv : (⟨v.1, by omega⟩ : Fin (m + n)) = v := Fin.ext rfl
      have huu : (⟨m + (u.1 - m), by omega⟩ : Fin (m + n)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hvv, huu]
      exact huv.symm

/-- Canonical binary encoding `BipartiteGraphInput ↪ List Bool` pairing unary part sizes `(m, n)`
with the raw row-major biadjacency bit-string `adjBits`. -/
@[expose] def encodeBipartiteInput : BipartiteGraphInput ↪ List Bool :=
  ⟨fun I ↦ Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (I.m, (I.n, I.adjBits)), by
    intro I₁ I₂ h
    have h1 := (Turing.MultiTapeTM.encPair _ _).injective h
    have h2 := congrArg Prod.snd h1
    cases I₁; cases I₂
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨hm, _⟩ := h1
    obtain ⟨hn, hb⟩ := h2
    subst hm; subst hn; subst hb; rfl⟩

end InputCarrier

/-! ### 2. Computable Degree-Bucket Relabeling Algorithm and Correctness -/

section ComputableAlgorithm

/-- Computable completeness check: whether every vertex `i < I.m` in $V_1$ is adjacent to all
vertices `j < I.n` in $V_2$. -/
@[expose] def BipartiteGraphInput.isComplete (I : BipartiteGraphInput) : Bool :=
  (List.range I.m).all fun i ↦ (List.range I.n).all fun j ↦ I.adjBit i j

/-- First non-universal vertex index in `0 ..< I.m` (or `0` when complete). -/
@[expose] def fastC1 (I : BipartiteGraphInput) : ℕ :=
  ((List.range I.m).find? fun i ↦ (List.range I.n).any fun j ↦ !(I.adjBit i j)).getD 0

/-- Relabeled vertex order on `0 ..< I.m` placing `fastC1 I` first. -/
@[expose] def fastOrderV1 (I : BipartiteGraphInput) : List ℕ :=
  fastC1 I :: (List.range I.m).filter fun i ↦ !(i == fastC1 I)

/-- Degree pairs `(j, deg(m + j))` for all `j < I.n`. -/
@[expose] def fastDegPairs (I : BipartiteGraphInput) : List (ℕ × ℕ) :=
  (List.range I.n).map fun j ↦ (j, (List.range I.m).countP fun i ↦ I.adjBit i j)

/-- Non-neighbors of `fastC1 I` in `0 ..< I.n`. -/
@[expose] def fastNonNbrs (I : BipartiteGraphInput) : List ℕ :=
  (List.range I.n).filter fun j ↦ !(I.adjBit (fastC1 I) j)

/-- Neighbors of `fastC1 I` in `0 ..< I.n`, ordered in non-increasing degree order by scanning
degree buckets `m, m - 1, ..., 0`. -/
@[expose] def fastNbrs (I : BipartiteGraphInput) : List ℕ :=
  (List.range (I.m + 1)).reverse.flatMap fun d ↦
    ((fastDegPairs I).filter fun p ↦ I.adjBit (fastC1 I) p.1 && (p.2 == d)).map Prod.fst

/-- Ordered list of `V_2` indices `0 ..< I.n` with `fastNonNbrs I` before `fastNbrs I`. -/
@[expose] def fastV2List (I : BipartiteGraphInput) : List ℕ :=
  fastNonNbrs I ++ fastNbrs I

/-- Shifted `V_2` indices `I.m + j` in `fastV2List I` order. -/
@[expose] def fastOrderV2 (I : BipartiteGraphInput) : List ℕ :=
  (fastV2List I).map (fun j ↦ I.m + j)

/-- Definitional equality for `BipartiteGraphInput.isComplete`. -/
theorem BipartiteGraphInput.isComplete_def (I : BipartiteGraphInput) :
    I.isComplete = ((List.range I.m).all fun i ↦ (List.range I.n).all fun j ↦ I.adjBit i j) :=
  rfl
/-- Definitional equality for `fastC1`. -/
theorem fastC1_def (I : BipartiteGraphInput) : fastC1 I =
    ((List.range I.m).find? fun i ↦ (List.range I.n).any fun j ↦ !(I.adjBit i j)).getD 0 := rfl
/-- Definitional equality for `fastOrderV1`. -/
theorem fastOrderV1_def (I : BipartiteGraphInput) :
    fastOrderV1 I = fastC1 I :: (List.range I.m).filter fun i ↦ !(i == fastC1 I) := rfl
/-- Definitional equality for `fastDegPairs`. -/
theorem fastDegPairs_def (I : BipartiteGraphInput) : fastDegPairs I =
    (List.range I.n).map fun j ↦ (j, (List.range I.m).countP fun i ↦ I.adjBit i j) := rfl
/-- Definitional equality for `fastNonNbrs`. -/
theorem fastNonNbrs_def (I : BipartiteGraphInput) :
    fastNonNbrs I = (List.range I.n).filter fun j ↦ !(I.adjBit (fastC1 I) j) := rfl
/-- Definitional equality for `fastNbrs`. -/
theorem fastNbrs_def (I : BipartiteGraphInput) : fastNbrs I =
    (List.range (I.m + 1)).reverse.flatMap fun d ↦
      ((fastDegPairs I).filter fun p ↦ I.adjBit (fastC1 I) p.1 && (p.2 == d)).map Prod.fst := rfl
/-- Definitional equality for `fastV2List`. -/
theorem fastV2List_def (I : BipartiteGraphInput) :
    fastV2List I = fastNonNbrs I ++ fastNbrs I := rfl
/-- Definitional equality for `fastOrderV2`. -/
theorem fastOrderV2_def (I : BipartiteGraphInput) :
    fastOrderV2 I = (fastV2List I).map (fun j ↦ I.m + j) := rfl

/-- Computable $O(mn)$ relabeling algorithm over vertex indices `0 ..< I.m + I.n`. Uses an explicit
non-universal search (`List.find?`) and $O(mn)$ degree-bucket ordering over `d ∈ {m, ..., 0}` in
place of `Classical.choose`, `Finset.toList`, and `List.mergeSort`. -/
@[expose] def fastRelabelingPerms (I : BipartiteGraphInput) : List (List ℕ) :=
  if I.isComplete then
    [List.range (I.m + I.n),
     (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse]
  else
    let c₁ := fastC1 I
    let orderV₁ := fastOrderV1 I
    let nonNbrs := fastNonNbrs I
    let nbrs := fastNbrs I
    let v2List := fastV2List I
    let v2Rev := v2List.reverse
    let orderV₂ := fastOrderV2 I
    let w0 := orderV₁.tail.reverse ++ (nonNbrs.map (fun j ↦ I.m + j)) ++ [c₁] ++
      (nbrs.map (fun j ↦ I.m + j))
    let middle := orderV₁.tail.flatMap fun a ↦
      if v2Rev.any (fun j ↦ !(I.adjBit a j)) then
        [orderV₁.filter (fun x ↦ !(x == a)) ++
          ((v2Rev.filter fun j ↦ !(I.adjBit a j)).map (fun j ↦ I.m + j)) ++ [a] ++
          ((v2Rev.filter fun j ↦ I.adjBit a j).map (fun j ↦ I.m + j))]
      else []
    let univ :=
      if orderV₁.any (fun a ↦ v2List.all fun j ↦ I.adjBit a j) then
        [orderV₁ ++ orderV₂.reverse]
      else []
    w0 :: middle ++ univ

/-- Flattened word produced by `fastRelabelingPerms I`. -/
@[expose] def fastRelabelingWord (I : BipartiteGraphInput) : List ℕ :=
  (fastRelabelingPerms I).flatten

/-- Lift a list of natural-number vertex indices to `Fin N` via bounds checking. -/
private def liftFinList (N : ℕ) : List ℕ → List (Fin N) :=
  List.filterMap fun k ↦ if hk : k < N then some ⟨k, hk⟩ else none

/-- Computable relabeling permutation list on `Fin (m + n)` for any `SimpleGraph (Fin (m + n))`
with decidable adjacency. -/
def computableRelabelingPerms (m n : ℕ) (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj] : List (List (Fin (m + n))) :=
  (fastRelabelingPerms (BipartiteGraphInput.ofSimpleGraph m n G)).map (liftFinList (m + n))

/-- Concatenated word produced by `computableRelabelingPerms m n G`. -/
def computableRelabelingWord (m n : ℕ) (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj] : List (Fin (m + n)) :=
  (computableRelabelingPerms m n G).flatten

private def fastBaseOrder (I : BipartiteGraphInput) : List ℕ :=
  fastOrderV1 I ++ fastOrderV2 I

theorem fastRelabelingPerms_of_complete (I : BipartiteGraphInput)
    (hc : I.isComplete = true) :
    fastRelabelingPerms I =
      [List.range (I.m + I.n),
       (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse] := by
  simp [fastRelabelingPerms, hc]

theorem fastRelabelingPerms_of_not_complete (I : BipartiteGraphInput)
    (hnc : I.isComplete = false) :
    fastRelabelingPerms I =
      let v2Rev := (fastV2List I).reverse
      let w0 := (fastOrderV1 I).tail.reverse ++ ((fastNonNbrs I).map (fun j ↦ I.m + j)) ++
        [fastC1 I] ++ ((fastNbrs I).map (fun j ↦ I.m + j))
      let middle := (fastOrderV1 I).tail.flatMap fun a ↦
        if v2Rev.any (fun j ↦ !(I.adjBit a j)) then
          [(fastOrderV1 I).filter (fun x ↦ !(x == a)) ++
            ((v2Rev.filter fun j ↦ !(I.adjBit a j)).map (fun j ↦ I.m + j)) ++ [a] ++
            ((v2Rev.filter fun j ↦ I.adjBit a j).map (fun j ↦ I.m + j))]
        else []
      let univ :=
        if (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) then
          [fastOrderV1 I ++ (fastOrderV2 I).reverse]
        else []
      w0 :: middle ++ univ := by
  simp [fastRelabelingPerms, hnc]

private lemma liftFinList_map_val {N : ℕ} (f : Fin N → ℕ) (hf : ∀ x, f x < N) (l : List (Fin N)) :
    liftFinList N (l.map f) = l.map (fun x ↦ ⟨f x, hf x⟩) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [liftFinList, List.map_cons, List.filterMap_cons, hf x, ↓reduceDIte]
    exact congrArg (_ :: ·) ih

private lemma liftFinList_of_lt {N : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < N) :
    (liftFinList N l).map Fin.val = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < N := hl x (by simp)
    simp only [liftFinList, List.filterMap_cons, hx, ↓reduceDIte, List.map_cons]
    exact congrArg (x :: ·) (ih fun y hy ↦ hl y (by simp [hy]))

private lemma liftFinList_nodup {N : ℕ} {l : List ℕ} (hl : l.Nodup) (hlt : ∀ x ∈ l, x < N) :
    (liftFinList N l).Nodup := by
  refine List.Nodup.of_map Fin.val ?_
  rw [liftFinList_of_lt hlt]
  exact hl

private lemma mem_liftFinList {N : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < N) {x : Fin N} :
    x ∈ liftFinList N l ↔ x.1 ∈ l := by
  constructor
  · intro hx
    have := List.mem_map_of_mem (f := Fin.val) hx
    rwa [liftFinList_of_lt hlt] at this
  · intro hx
    induction l with
    | nil => cases hx
    | cons y ys ih =>
      have hy : y < N := hlt y (by simp)
      simp only [liftFinList, List.filterMap_cons, hy, ↓reduceDIte, List.mem_cons]
      rcases List.mem_cons.mp hx with hxy | hys
      · left; exact Fin.ext hxy
      · right; exact ih (fun z hz ↦ hlt z (by simp [hz])) hys

private lemma nodup_append_disjoint {α : Type*} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hdisj : ∀ x, x ∈ l₁ → x ∈ l₂ → False) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx₁ _ hx₂ hxy ↦ hdisj x hx₁ (hxy ▸ hx₂)⟩

private lemma filter_ne_eq_take_append_drop {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hl : l.Nodup) {idx : ℕ} (hidx : idx < l.length) :
    l.filter (fun x ↦ !(x == l[idx])) = l.take idx ++ l.drop (idx + 1) := by
  induction l generalizing idx with
  | nil => cases hidx
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact List.filter_eq_self.mpr fun z hz ↦ by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact fun hzy ↦ hl.1 (hzy ▸ hz)
    | succ k =>
      have hk : k < ys.length := by simpa using hidx
      have hne : y ≠ ys[k] := fun h ↦ hl.1 (h ▸ List.getElem_mem hk)
      have hfilt : (!(y == ys[k])) = true := by simp [hne]
      simp only [List.getElem_cons_succ, List.filter_cons, hfilt, ↓reduceIte,
        List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (y :: ·) (ih hl.2 hk)

private lemma list_filter_map_eq_filter {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter (fun x ↦ p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : p (f x)
    · simp only [h, ↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ih

private lemma list_range_filter_ico {N a b : ℕ} (ha : a ≤ b) (hb : b ≤ N) :
    (List.range N).filter (fun k ↦ decide (a ≤ k ∧ k < b)) =
      (List.range (b - a)).map (a + ·) := by
  induction N generalizing a b with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    simp
  | succ M ih =>
    by_cases hbm : b ≤ M
    · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hfail : decide (a ≤ M ∧ M < b) = false := decide_eq_false (by omega)
      simp only [hfail, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih ha hbm
    · obtain rfl : b = M + 1 := by omega
      by_cases ham : a ≤ M
      · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        have hok : decide (a ≤ M ∧ M < M + 1) = true := decide_eq_true (by omega)
        have hfilt_M : (List.range M).filter (fun k ↦ decide (a ≤ k ∧ k < M + 1)) =
            (List.range M).filter (fun k ↦ decide (a ≤ k ∧ k < M)) :=
          List.filter_congr fun k hk ↦ by
            have hk' : k < M := List.mem_range.mp hk
            exact decide_eq_decide.mpr (by omega)
        have hsub : M + 1 - a = (M - a) + 1 := by omega
        simp only [hok, ↓reduceIte, hfilt_M, ih ham (le_refl M), hsub, List.range_succ,
          List.map_append, List.map_cons, List.map_nil]
        congr 1; simp; omega
      · obtain rfl : a = M + 1 := by omega
        have hzero : M + 1 - (M + 1) = 0 := by omega
        rw [hzero, List.range_zero, List.map_nil, List.filter_eq_nil_iff]
        intro k hk
        rw [List.mem_range] at hk
        simp only [decide_eq_true_eq, not_and]; omega

private lemma finIco_map_eq_take_drop {N : ℕ} {f : Fin N → ℕ} {l : List ℕ}
    (hlen : l.length = N) (hf : ∀ i : Fin N, f i = l[i.1]'(i.isLt.trans_eq hlen.symm))
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ N) :
    ((List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b))).map f =
      (l.drop a).take (b - a) := by
  have hmap_val :
      ((List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b))).map Fin.val =
        (List.range (b - a)).map (a + ·) := by
    rw [← list_filter_map_eq_filter Fin.val (fun k ↦ decide (a ≤ k ∧ k < b))]
    have hfin : (List.finRange N).map Fin.val = List.range N :=
      List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
    rw [hfin, list_range_filter_ico ha hb]
  have hlhs :
      ((List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b))).map f =
        (List.finRange (b - a)).map fun k ↦ l[a + k.1]'(by have := k.isLt; omega) := by
    have hlen_f :
        ((List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b))).length =
          b - a := by
      simpa [List.length_map] using congrArg List.length hmap_val
    refine List.ext_getElem (by rw [List.length_map, List.length_map, hlen_f, List.length_finRange])
        fun k hk₁ hk₂ ↦ ?_
    rw [List.length_map] at hk₁
    have hk_ba : k < b - a := hlen_f ▸ hk₁
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    simp only [Fin.val_cast]
    have hval_k := congrArg (fun xs ↦ xs[k]?) hmap_val
    rw [List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hk_ba), List.getElem_range] at hval_k
    have hval_eq :
        ((List.finRange N).filter (fun x : Fin N ↦ decide (a ≤ x.1 ∧ x.1 < b)))[k].1 = a + k := by
      simpa using hval_k
    rw [hf]
    simp_rw [hval_eq]
  rw [hlhs]
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_map, List.length_finRange, List.length_take, List.length_drop, hlen]; omega
  · rw [List.getElem_map, List.getElem_finRange, List.getElem_take, List.getElem_drop]
    simp only [Fin.val_cast]

private lemma find?_mem_and_pred {α : Type*} (p : α → Bool) (l : List α) {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    cases hpx : p x
    · simp only [hpx] at h; exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    · simp only [hpx, Option.some.injEq] at h; subst h; exact ⟨List.mem_cons_self, hpx⟩

private lemma isComplete_eq_false_iff (I : BipartiteGraphInput) :
    I.isComplete = false ↔ ∃ i < I.m, ∃ j < I.n, I.adjBit i j = false := by
  rw [BipartiteGraphInput.isComplete, ← Bool.not_eq_true]
  simp only [List.all_eq_true, List.mem_range, not_forall, Bool.not_eq_true, exists_prop]

theorem fastC1_spec (I : BipartiteGraphInput) (hnc : I.isComplete = false) :
    fastC1 I < I.m ∧ ∃ j < I.n, I.adjBit (fastC1 I) j = false := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hbit₀⟩ := (isComplete_eq_false_iff I).mp hnc
  let p : ℕ → Bool := fun i ↦ (List.range I.n).any fun j ↦ !(I.adjBit i j)
  have hp₀ : p i₀ = true := by
    simp only [p, List.any_eq_true, List.mem_range, Bool.not_eq_true']
    exact ⟨j₀, hj₀, hbit₀⟩
  have hne_none : (List.range I.m).find? p ≠ none := fun hnone ↦ by
    have := List.find?_eq_none.mp hnone i₀ (List.mem_range.mpr hi₀)
    simp [hp₀] at this
  cases hfind : (List.range I.m).find? p with
  | none => exact (hne_none hfind).elim
  | some c =>
    obtain ⟨hmem, hpc⟩ := find?_mem_and_pred p (List.range I.m) hfind
    have hc_eq : fastC1 I = c := by simp [fastC1, p, hfind]
    rw [hc_eq]
    refine ⟨List.mem_range.mp hmem, ?_⟩
    simpa [p] using hpc

theorem fastOrderV1_props (I : BipartiteGraphInput) (hnc : I.isComplete = false) :
    (fastOrderV1 I).Nodup ∧ (∀ x, x ∈ fastOrderV1 I ↔ x < I.m) ∧
      (fastOrderV1 I).length = I.m := by
  obtain ⟨hc1, _⟩ := fastC1_spec I hnc
  have hnodup : (fastOrderV1 I).Nodup := by
    rw [fastOrderV1, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, (List.nodup_range).filter _⟩
    simp at hmem
  have hmem : ∀ x, x ∈ fastOrderV1 I ↔ x < I.m := fun x ↦ by
    rw [fastOrderV1, List.mem_cons, List.mem_filter, List.mem_range]
    constructor
    · rintro (rfl | ⟨hx, _⟩) <;> assumption
    · intro hx; by_cases hxc : x = fastC1 I
      · exact Or.inl hxc
      · exact Or.inr ⟨hx, by simpa using hxc⟩
  have hlen : (fastOrderV1 I).length = I.m := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have hs : (fastOrderV1 I).toFinset = Finset.range I.m := by ext x; simp [hmem x]
    rw [hs, Finset.card_range]
  exact ⟨hnodup, hmem, hlen⟩

private lemma countP_adjBit_le (I : BipartiteGraphInput) (j : ℕ) :
    (List.range I.m).countP (fun i ↦ I.adjBit i j) ≤ I.m :=
  (List.countP_le_length).trans (by simp)

private lemma countP_adjBit_eq_degree (I : BipartiteGraphInput) {j : ℕ} (hj : j < I.n) :
    (List.range I.m).countP (fun i ↦ I.adjBit i j) =
      I.toSimpleGraph.degree ⟨I.m + j, by omega⟩ := by
  let v : Fin (I.m + I.n) := ⟨I.m + j, by omega⟩
  change _ = I.toSimpleGraph.degree v
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_range).filter _),
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i, by simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; omega⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun u hu ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    rw [SimpleGraph.mem_neighborFinset]
    exact Or.inr ⟨hi.1, le_self_add, by simpa [v] using hi.2⟩
  · rw [SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hu1, _⟩ | ⟨hu1, _, hbit⟩
    · dsimp only [v] at hu1; omega
    · refine ⟨u.1, ?_, Fin.ext rfl⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨hu1, by simpa [v] using hbit⟩

private lemma mem_fastDegPairs_iff (I : BipartiteGraphInput) {p : ℕ × ℕ} :
    p ∈ fastDegPairs I ↔
      p.1 < I.n ∧ p.2 = (List.range I.m).countP (fun i ↦ I.adjBit i p.1) := by
  simp only [fastDegPairs, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨hj, rfl⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, by ext <;> [rfl; exact hp2.symm]⟩⟩

private lemma fastDegPairs_nodup_fst (I : BipartiteGraphInput) :
    ((fastDegPairs I).map Prod.fst).Nodup := by
  have : (fastDegPairs I).map Prod.fst = List.range I.n := by
    simp [fastDegPairs, List.map_map, Function.comp_def]
  rw [this]; exact List.nodup_range

private lemma fastNonNbrs_props (I : BipartiteGraphInput) :
    (fastNonNbrs I).Nodup ∧
      ∀ j, j ∈ fastNonNbrs I ↔ j < I.n ∧ I.adjBit (fastC1 I) j = false :=
  ⟨(List.nodup_range).filter _, fun j ↦ by simp [fastNonNbrs]⟩

private lemma fastNbrs_props (I : BipartiteGraphInput) :
    (fastNbrs I).Nodup ∧
      (∀ j, j ∈ fastNbrs I ↔ j < I.n ∧ I.adjBit (fastC1 I) j = true) ∧
      (fastNbrs I).Pairwise (fun a b ↦
        (List.range I.m).countP (fun i ↦ I.adjBit i b) ≤
          (List.range I.m).countP (fun i ↦ I.adjBit i a)) := by
  let deg : ℕ → ℕ := fun j ↦ (List.range I.m).countP (fun i ↦ I.adjBit i j)
  let bucket : ℕ → List ℕ := fun d ↦
    ((fastDegPairs I).filter fun p ↦ I.adjBit (fastC1 I) p.1 && (p.2 == d)).map Prod.fst
  have hbucket_sub : ∀ d, (bucket d).Sublist ((fastDegPairs I).map Prod.fst) := fun d ↦
    List.filter_sublist.map Prod.fst
  have hbucket_nodup : ∀ d, (bucket d).Nodup := fun d ↦
    (fastDegPairs_nodup_fst I).sublist (hbucket_sub d)
  have hmem_bucket : ∀ d j, j ∈ bucket d ↔
      j < I.n ∧ I.adjBit (fastC1 I) j = true ∧ deg j = d := by
    intro d j
    simp only [bucket, List.mem_map, List.mem_filter, mem_fastDegPairs_iff, Bool.and_eq_true,
      beq_iff_eq]
    exact ⟨fun ⟨p, ⟨⟨hp1, hp2⟩, hb, hd⟩, h⟩ ↦ h ▸ ⟨hp1, hb, hp2.symm.trans hd⟩,
      fun ⟨hj, hb, hd⟩ ↦ ⟨(j, deg j), ⟨⟨hj, rfl⟩, hb, hd⟩, rfl⟩⟩
  have hflat_nodup : ∀ (ds : List ℕ), ds.Nodup → (ds.flatMap bucket).Nodup := by
    intro ds hds
    induction ds with
    | nil => simp
    | cons d ds' ih =>
      rw [List.nodup_cons] at hds
      rw [List.flatMap_cons]
      refine nodup_append_disjoint (hbucket_nodup d) (ih hds.2) fun x hx₁ hx₂ ↦ ?_
      obtain ⟨_, _, hd⟩ := (hmem_bucket d x).mp hx₁
      obtain ⟨d', hd'_mem, hxd'⟩ := List.mem_flatMap.mp hx₂
      obtain ⟨_, _, hd'⟩ := (hmem_bucket d' x).mp hxd'
      exact hds.1 (hd ▸ hd' ▸ hd'_mem)
  have hnodup : (fastNbrs I).Nodup :=
    hflat_nodup _ (List.nodup_reverse.mpr List.nodup_range)
  have hmem : ∀ j, j ∈ fastNbrs I ↔ j < I.n ∧ I.adjBit (fastC1 I) j = true := fun j ↦ by
    change j ∈ (List.range (I.m + 1)).reverse.flatMap bucket ↔ _
    rw [List.mem_flatMap]
    refine ⟨fun ⟨d, _, hj⟩ ↦ ⟨((hmem_bucket d j).mp hj).1, ((hmem_bucket d j).mp hj).2.1⟩,
      fun ⟨hj, hb⟩ ↦ ⟨deg j, List.mem_reverse.mpr (List.mem_range.mpr
        (Nat.lt_succ_of_le (countP_adjBit_le I j))), (hmem_bucket (deg j) j).mpr ⟨hj, hb, rfl⟩⟩⟩
  have hpw : (fastNbrs I).Pairwise (fun a b ↦ deg b ≤ deg a) := by
    change ((List.range (I.m + 1)).reverse.flatMap bucket).Pairwise (fun a b ↦ deg b ≤ deg a)
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ ↦ List.pairwise_iff_forall_sublist.mpr fun {a b} hab ↦ ?_, ?_⟩
    · have ha := (hmem_bucket d a).mp (hab.subset (by simp))
      have hb := (hmem_bucket d b).mp (hab.subset (by simp))
      omega
    · have hds : (List.range (I.m + 1)).reverse.Pairwise (fun d₁ d₂ ↦ d₂ < d₁) := by
        rw [List.pairwise_reverse]; exact List.pairwise_lt_range
      refine hds.imp fun {d₁ d₂} hlt a ha b hb ↦ ?_
      have hda := (hmem_bucket d₁ a).mp ha
      have hdb := (hmem_bucket d₂ b).mp hb
      omega
  exact ⟨hnodup, hmem, hpw⟩

theorem fastV2List_props (I : BipartiteGraphInput) :
    (fastV2List I).Nodup ∧ (∀ j, j ∈ fastV2List I ↔ j < I.n) ∧
      (fastV2List I).length = I.n := by
  obtain ⟨hn1, hm1⟩ := fastNonNbrs_props I
  obtain ⟨hn2, hm2, _⟩ := fastNbrs_props I
  have hnodup : (fastV2List I).Nodup :=
    nodup_append_disjoint hn1 hn2 fun j hj1 hj2 ↦ by
      have h1 := ((hm1 j).mp hj1).2
      have h2 := ((hm2 j).mp hj2).2
      rw [h1] at h2; cases h2
  have hmem : ∀ j, j ∈ fastV2List I ↔ j < I.n := fun j ↦ by
    rw [fastV2List, List.mem_append, hm1, hm2]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ ?_⟩
    cases hbit : I.adjBit (fastC1 I) j
    · exact Or.inl ⟨hj, rfl⟩
    · exact Or.inr ⟨hj, rfl⟩
  have hlen : (fastV2List I).length = I.n := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have hs : (fastV2List I).toFinset = Finset.range I.n := by ext j; simp [hmem j]
    rw [hs, Finset.card_range]
  exact ⟨hnodup, hmem, hlen⟩

private lemma fastBaseOrder_props (I : BipartiteGraphInput) (hnc : I.isComplete = false) :
    (fastBaseOrder I).Nodup ∧ (∀ x, x ∈ fastBaseOrder I ↔ x < I.m + I.n) ∧
      (fastBaseOrder I).length = I.m + I.n := by
  obtain ⟨hn1, hm1, hl1⟩ := fastOrderV1_props I hnc
  obtain ⟨hn2, hm2, hl2⟩ := fastV2List_props I
  have hn2' : (fastOrderV2 I).Nodup := hn2.map fun a b h ↦ by omega
  have hm2' : ∀ x, x ∈ fastOrderV2 I ↔ I.m ≤ x ∧ x < I.m + I.n := fun x ↦ by
    simp only [fastOrderV2, List.mem_map, hm2]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨le_self_add, by omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨x - I.m, by omega, by omega⟩⟩
  have hnodup : (fastBaseOrder I).Nodup :=
    nodup_append_disjoint hn1 hn2' fun x hx1 hx2 ↦ by
      have h1 := (hm1 x).mp hx1; have h2 := (hm2' x).mp hx2; omega
  have hmem : ∀ x, x ∈ fastBaseOrder I ↔ x < I.m + I.n := fun x ↦ by
    rw [fastBaseOrder, List.mem_append, hm1, hm2']; omega
  have hlen : (fastBaseOrder I).length = I.m + I.n := by
    rw [fastBaseOrder, List.length_append, hl1, fastOrderV2, List.length_map, hl2]
  exact ⟨hnodup, hmem, hlen⟩

private noncomputable def fastEquiv (I : BipartiteGraphInput) (hnc : I.isComplete = false) :
    Fin (I.m + I.n) ≃ Fin (I.m + I.n) := by
  have hprops := fastBaseOrder_props I hnc
  have hbij : Function.Bijective (fun i : Fin (I.m + I.n) ↦
      (⟨(fastBaseOrder I)[i.1]'(i.isLt.trans_eq hprops.2.2.symm),
        (hprops.2.1 _).mp
          (List.getElem_mem (i.isLt.trans_eq hprops.2.2.symm))⟩ :
          Fin (I.m + I.n))) := by
    refine ⟨fun i j hij ↦ Fin.ext (hprops.1.getElem_inj_iff.mp (congrArg Fin.val hij)), fun v ↦ ?_⟩
    obtain ⟨idx, hidx, hv⟩ := List.mem_iff_getElem.mp ((hprops.2.1 v.1).mpr v.isLt)
    exact ⟨⟨idx, hidx.trans_eq hprops.2.2⟩, Fin.ext hv⟩
  exact (Equiv.ofBijective _ hbij).symm

private lemma fastEquiv_symm_val (I : BipartiteGraphInput) (hnc : I.isComplete = false)
    (i : Fin (I.m + I.n)) :
    ((fastEquiv I hnc).symm i).1 =
      (fastBaseOrder I)[i.1]'(i.isLt.trans_eq (fastBaseOrder_props I hnc).2.2.symm) :=
  rfl

private lemma fastRelabelingPerms_eq_stepSix (I : BipartiteGraphInput)
    (hnc : I.isComplete = false) :
    let e := fastEquiv I hnc
    let k₁ := (fastNonNbrs I).length
    let G' := I.toSimpleGraph.comap e.symm
    fastRelabelingPerms I =
      (stepSixPerms G' k₁).map (List.map (fun x ↦ (e.symm x).1)) := by
  intro e k₁ G'
  have hprops := fastBaseOrder_props I hnc
  have hlen_base : (fastBaseOrder I).length = I.m + I.n := hprops.2.2
  have ⟨hn1, hm1, hl1⟩ := fastOrderV1_props I hnc
  have ⟨hn2, hm2, hl2⟩ := fastV2List_props I
  have ⟨hc1, _⟩ := fastC1_spec I hnc
  have hm_pos : 1 ≤ I.m := by omega
  have hk1_le : k₁ ≤ I.n := by
    rw [← hl2, fastV2List, List.length_append]; exact Nat.le_add_right _ _
  let ico := fun a b ↦
    (List.finRange (I.m + I.n)).filter (fun x : Fin (I.m + I.n) ↦ decide (a ≤ x.1 ∧ x.1 < b))
  have hico_map : ∀ a b, a ≤ b → b ≤ I.m + I.n →
      (ico a b).map (fun x ↦ (e.symm x).1) = ((fastBaseOrder I).drop a).take (b - a) :=
    fun a b ha hb ↦ finIco_map_eq_take_drop hlen_base (fastEquiv_symm_val I hnc) ha hb
  have hdrop_V1 : (fastBaseOrder I).take I.m = fastOrderV1 I := by
    rw [fastBaseOrder, List.take_left' hl1]
  have hico_0_m : (ico 0 I.m).map (fun x ↦ (e.symm x).1) = fastOrderV1 I := by
    simpa [List.drop_zero, Nat.sub_zero, hdrop_V1] using hico_map 0 I.m (Nat.zero_le _) (by omega)
  have hico_0_1 : (ico 0 1).map (fun x ↦ (e.symm x).1) = [fastC1 I] := by
    rw [hico_map 0 1 (by omega) (by omega), List.drop_zero, fastBaseOrder, fastOrderV1,
      List.cons_append, List.take_succ_cons, List.take_zero]
  have hico_1_m : (ico 1 I.m).map (fun x ↦ (e.symm x).1) = (fastOrderV1 I).tail := by
    have htl_len : ((List.range I.m).filter fun i ↦ !(i == fastC1 I)).length = I.m - 1 := by
      have hlen1 := hl1
      rw [fastOrderV1, List.length_cons] at hlen1
      omega
    rw [hico_map 1 I.m hm_pos (by omega), fastBaseOrder, fastOrderV1, List.cons_append,
      List.drop_succ_cons, List.drop_zero, List.take_left' htl_len]
    rfl
  have horderV2_eq : fastOrderV2 I =
      (fastNonNbrs I).map (I.m + ·) ++ (fastNbrs I).map (I.m + ·) := by
    simp [fastOrderV2, fastV2List, List.map_append]
  have hico_m_mk1 : (ico I.m (I.m + k₁)).map (fun x ↦ (e.symm x).1) =
      (fastNonNbrs I).map (I.m + ·) := by
    rw [hico_map I.m (I.m + k₁) (by omega) (by omega), fastBaseOrder, List.drop_left' hl1,
      horderV2_eq, Nat.add_sub_cancel_left, List.take_left' (by simp [k₁])]
  have hico_mk1_mn : (ico (I.m + k₁) (I.m + I.n)).map (fun x ↦ (e.symm x).1) =
      (fastNbrs I).map (I.m + ·) := by
    rw [hico_map (I.m + k₁) (I.m + I.n) (by omega) (by omega), fastBaseOrder, horderV2_eq,
      ← List.append_assoc, List.drop_left' (by rw [List.length_append, hl1, List.length_map]),
      List.take_of_length_le]
    rw [List.length_map]
    have : (fastV2List I).length = k₁ + (fastNbrs I).length := by simp [fastV2List, k₁]
    omega
  have hico_m_mn : (ico I.m (I.m + I.n)).map (fun x ↦ (e.symm x).1) = fastOrderV2 I := by
    rw [hico_map I.m (I.m + I.n) (by omega) (by omega), fastBaseOrder, List.drop_left' hl1,
      Nat.add_sub_cancel_left, List.take_of_length_le]
    rw [fastOrderV2, List.length_map, hl2]
  have hadj_iff : ∀ (i : Fin (I.m + I.n)) (hi : i.1 < I.m) (j : Fin (I.m + I.n))
      (hj : I.m ≤ j.1),
      decide (G'.Adj i j) = I.adjBit (e.symm i).1 ((e.symm j).1 - I.m) := by
    intro i hi j hj
    have hi1 : (e.symm i).1 < I.m := by
      have hmem_v1 : (e.symm i).1 ∈ (fastOrderV1 I) := by
        rw [← hico_0_m, List.mem_map]
        exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hi]⟩, rfl⟩
      exact (hm1 _).mp hmem_v1
    have hj2 : I.m ≤ (e.symm j).1 := by
      have hmem_v2 : (e.symm j).1 ∈ fastOrderV2 I := by
        rw [← hico_m_mn, List.mem_map]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hj, j.isLt]⟩, rfl⟩
      rw [fastOrderV2, List.mem_map] at hmem_v2
      obtain ⟨r, _, hr⟩ := hmem_v2; omega
    simp only [G', SimpleGraph.comap_adj, BipartiteGraphInput.toSimpleGraph]
    cases hbit : I.adjBit (e.symm i).1 ((e.symm j).1 - I.m)
    · simp only [decide_eq_false_iff_not, not_or, not_and]
      exact ⟨fun _ _ h ↦ by simp at h, fun h _ _ ↦ by omega⟩
    · simp only [decide_eq_true_eq]; exact Or.inl ⟨hi1, hj2, by simp⟩
  have hmem_ico_0_m : ∀ x ∈ ico 0 I.m, x.1 < I.m :=
    fun x hx ↦ (show 0 ≤ x.1 ∧ x.1 < I.m by simpa [ico] using hx).2
  have hmem_ico_1_m : ∀ x ∈ ico 1 I.m, x.1 < I.m :=
    fun x hx ↦ (show 1 ≤ x.1 ∧ x.1 < I.m by simpa [ico] using hx).2
  have hmem_ico_m_mn : ∀ x ∈ ico I.m (I.m + I.n), I.m ≤ x.1 :=
    fun x hx ↦ (show I.m ≤ x.1 ∧ x.1 < I.m + I.n by simpa [ico] using hx).1
  dsimp only [ico] at hico_0_m hico_0_1 hico_1_m hico_m_mk1 hico_mk1_mn hico_m_mn
  have hstep : stepSixPerms G' k₁ =
      (((ico 1 I.m).reverse ++ ico I.m (I.m + k₁) ++ ico 0 1 ++ ico (I.m + k₁) (I.m + I.n)) ::
        ((ico 1 I.m).filterMap fun i ↦
          if ∃ j ∈ ico I.m (I.m + I.n), ¬ G'.Adj i j then
            some (ico 0 i.1 ++ ico (i.1 + 1) I.m ++
              ((ico I.m (I.m + I.n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++ [i] ++
              ((ico I.m (I.m + I.n)).filter (fun j ↦ G'.Adj i j)).reverse)
          else none) ++
        (if ∃ i ∈ ico 0 I.m, ∀ j ∈ ico I.m (I.m + I.n), G'.Adj i j then
          [ico 0 I.m ++ (ico I.m (I.m + I.n)).reverse]
        else [])) := rfl
  rw [fastRelabelingPerms_of_not_complete I hnc, hstep]
  dsimp only [ico]
  rw [List.map_append, List.map_cons]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· :: ·) ?_ ?_) ?_
  · simp only [List.map_append, List.map_reverse, hico_1_m, hico_m_mk1, hico_0_1, hico_mk1_mn]
  · rw [← hico_1_m, List.map_filterMap, List.flatMap_map]
    have hcongr_list : ∀ i ∈ ico 1 I.m,
        (decide (∃ j ∈ ico I.m (I.m + I.n), ¬ G'.Adj i j) =
          (fastV2List I).reverse.any (fun j ↦ !(I.adjBit (e.symm i).1 j))) ∧
        ((ico 0 i.1 ++ ico (i.1 + 1) I.m ++
          ((ico I.m (I.m + I.n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++ [i] ++
          ((ico I.m (I.m + I.n)).filter (fun j ↦ G'.Adj i j)).reverse).map
            (fun x ↦ (e.symm x).1) =
          (fastOrderV1 I).filter (fun x ↦ !(x == (e.symm i).1)) ++
            (((fastV2List I).reverse.filter fun j ↦
              !(I.adjBit (e.symm i).1 j)).map (fun j ↦ I.m + j)) ++ [(e.symm i).1] ++
            (((fastV2List I).reverse.filter fun j ↦
              I.adjBit (e.symm i).1 j).map (fun j ↦ I.m + j))) := by
      intro i hi
      have him : i.1 < I.m := hmem_ico_1_m i hi
      have hv2_rev : (fastV2List I).reverse.map (fun j ↦ I.m + j) =
          ((ico I.m (I.m + I.n)).map (fun x ↦ (e.symm x).1)).reverse := by
        rw [hico_m_mn, fastOrderV2, List.map_reverse]
      have hany : decide (∃ j ∈ ico I.m (I.m + I.n), ¬ G'.Adj i j) =
          (fastV2List I).reverse.any (fun j ↦ !(I.adjBit (e.symm i).1 j)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.any_eq_true, List.mem_reverse, Bool.not_eq_true']
        constructor
        · rintro ⟨j, hj, hnadj⟩
          have hj_v2 : (e.symm j).1 ∈ fastOrderV2 I := by
            rw [← hico_m_mn, List.mem_map]; exact ⟨j, hj, rfl⟩
          rw [fastOrderV2, List.mem_map] at hj_v2
          obtain ⟨r, hr, hre⟩ := hj_v2
          have hbit := hadj_iff i him j (hmem_ico_m_mn j hj)
          have hfalse : decide (G'.Adj i j) = false := decide_eq_false hnadj
          rw [hfalse, ← hre, Nat.add_sub_cancel_left] at hbit
          exact ⟨r, hr, hbit.symm⟩
        · rintro ⟨r, hr, hbit⟩
          have hr_v2 : I.m + r ∈ fastOrderV2 I := List.mem_map.mpr ⟨r, hr, rfl⟩
          rw [← hico_m_mn, List.mem_map] at hr_v2
          obtain ⟨j, hj, hje⟩ := hr_v2
          have hbit' := hadj_iff i him j (hmem_ico_m_mn j hj)
          rw [hje, Nat.add_sub_cancel_left, hbit, decide_eq_false_iff_not] at hbit'
          exact ⟨j, hj, hbit'⟩
      refine ⟨hany, ?_⟩
      have hpart1 : (ico 0 i.1 ++ ico (i.1 + 1) I.m).map (fun x ↦ (e.symm x).1) =
          (fastOrderV1 I).filter (fun x ↦ !(x == (e.symm i).1)) := by
        rw [List.map_append, hico_map 0 i.1 (Nat.zero_le _) (by omega),
          hico_map (i.1 + 1) I.m (by omega) (by omega), List.drop_zero, Nat.sub_zero]
        have htk : (fastBaseOrder I).take i.1 = (fastOrderV1 I).take i.1 := by
          rw [fastBaseOrder, List.take_append_of_le_length (by omega)]
        have hdr : ((fastBaseOrder I).drop (i.1 + 1)).take (I.m - (i.1 + 1)) =
            (fastOrderV1 I).drop (i.1 + 1) := by
          rw [← hdrop_V1, List.drop_take]
        have he_val : (e.symm i).1 = (fastOrderV1 I)[i.1]'(by omega) :=
          (fastEquiv_symm_val I hnc i).trans
            (List.getElem_append_left (as := fastOrderV1 I) (bs := fastOrderV2 I) (by omega))
        rw [htk, hdr, he_val, filter_ne_eq_take_append_drop hn1 (by omega)]
      have hfilt_not :
          (((ico I.m (I.m + I.n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse).map
            (fun x ↦ (e.symm x).1) =
          ((fastV2List I).reverse.filter fun j ↦ !(I.adjBit (e.symm i).1 j)).map
            (fun j ↦ I.m + j) := by
        rw [← List.filter_reverse]
        have h1 : ((ico I.m (I.m + I.n)).reverse.filter (fun j ↦ !(decide (G'.Adj i j)))).map
            (fun x ↦ (e.symm x).1) =
            ((ico I.m (I.m + I.n)).reverse.map (fun x ↦ (e.symm x).1)).filter
              (fun v ↦ !(I.adjBit (e.symm i).1 (v - I.m))) := by
          rw [list_filter_map_eq_filter]
          congr 1
          refine List.filter_congr fun j hj ↦ ?_
          rw [List.mem_reverse] at hj
          rw [hadj_iff i him j (hmem_ico_m_mn j hj)]
        have hcongr_neg :
            ((ico I.m (I.m + I.n)).reverse.filter (fun j ↦ decide (¬ G'.Adj i j))).map
              (fun x ↦ (e.symm x).1) =
            ((ico I.m (I.m + I.n)).reverse.filter (fun j ↦ !(decide (G'.Adj i j)))).map
              (fun x ↦ (e.symm x).1) := by
          congr 1
        rw [hcongr_neg, h1, List.map_reverse, ← hv2_rev, list_filter_map_eq_filter]
        congr 1; exact List.filter_congr fun r _ ↦ by rw [Nat.add_sub_cancel_left]
      have hfilt_pos :
          (((ico I.m (I.m + I.n)).filter (fun j ↦ G'.Adj i j)).reverse).map
            (fun x ↦ (e.symm x).1) =
          ((fastV2List I).reverse.filter fun j ↦ I.adjBit (e.symm i).1 j).map
            (fun j ↦ I.m + j) := by
        rw [← List.filter_reverse]
        have h1 : ((ico I.m (I.m + I.n)).reverse.filter (fun j ↦ decide (G'.Adj i j))).map
            (fun x ↦ (e.symm x).1) =
            ((ico I.m (I.m + I.n)).reverse.map (fun x ↦ (e.symm x).1)).filter
              (fun v ↦ I.adjBit (e.symm i).1 (v - I.m)) := by
          rw [list_filter_map_eq_filter]
          congr 1
          refine List.filter_congr fun j hj ↦ ?_
          rw [List.mem_reverse] at hj
          exact hadj_iff i him j (hmem_ico_m_mn j hj)
        rw [h1, List.map_reverse, ← hv2_rev, list_filter_map_eq_filter]
        congr 1; exact List.filter_congr fun r _ ↦ by rw [Nat.add_sub_cancel_left]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.map_append] at hpart1
      rw [hpart1, hfilt_not, hfilt_pos]
    have hind : ∀ L : List (Fin (I.m + I.n)), (∀ i ∈ L, i ∈ ico 1 I.m) →
        L.flatMap (fun a ↦
          if ((fastV2List I).reverse.any fun j ↦ !(I.adjBit (e.symm a).1 j)) = true then
            [(fastOrderV1 I).filter (fun x ↦ !(x == (e.symm a).1)) ++
              ((fastV2List I).reverse.filter fun j ↦
                !(I.adjBit (e.symm a).1 j)).map (fun j ↦ I.m + j) ++ [(e.symm a).1] ++
              ((fastV2List I).reverse.filter fun j ↦
                I.adjBit (e.symm a).1 j).map (fun j ↦ I.m + j)]
          else []) =
        L.filterMap (fun i ↦
          Option.map (List.map fun x ↦ (e.symm x).1)
            (if ∃ j ∈ ico I.m (I.m + I.n), ¬ G'.Adj i j then
              some (ico 0 i.1 ++ ico (i.1 + 1) I.m ++
                ((ico I.m (I.m + I.n)).filter (fun j ↦ ¬ G'.Adj i j)).reverse ++ [i] ++
                ((ico I.m (I.m + I.n)).filter (fun j ↦ G'.Adj i j)).reverse)
            else none)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨hguard, hbody⟩ := hcongr_list x (hL x (by simp))
        have ih' := ih fun y hy ↦ hL y (by simp [hy])
        simp only [List.flatMap_cons, List.filterMap_cons]
        by_cases hx_guard : ∃ j ∈ ico I.m (I.m + I.n), ¬ G'.Adj x j
        · have htr : ((fastV2List I).reverse.any fun j ↦ !(I.adjBit (e.symm x).1 j)) = true :=
            by simpa [hx_guard] using hguard.symm
          simp only [hx_guard, ↓reduceIte, htr, Option.map_some, List.cons_append]
          exact congrArg₂ (· :: ·) hbody.symm ih'
        · have hfl : ((fastV2List I).reverse.any fun j ↦ !(I.adjBit (e.symm x).1 j)) = false :=
            by simpa [hx_guard] using hguard.symm
          simp only [hx_guard, ↓reduceIte, hfl, Bool.false_eq_true, Option.map_none,
            List.nil_append]
          exact ih'
    exact hind _ fun _ h ↦ h
  · have huniv_iff : (∃ i ∈ ico 0 I.m, ∀ j ∈ ico I.m (I.m + I.n), G'.Adj i j) ↔
        (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) = true := by
      simp only [List.any_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨i, hi, hall⟩
        refine ⟨(e.symm i).1, ?_, fun j hj ↦ ?_⟩
        · rw [← hico_0_m, List.mem_map]; exact ⟨i, hi, rfl⟩
        · have hr_v2 : I.m + j ∈ fastOrderV2 I := List.mem_map.mpr ⟨j, hj, rfl⟩
          rw [← hico_m_mn, List.mem_map] at hr_v2
          obtain ⟨j', hj', hj'e⟩ := hr_v2
          have hbit := hadj_iff i (hmem_ico_0_m i hi) j' (hmem_ico_m_mn j' hj')
          rw [hj'e, Nat.add_sub_cancel_left] at hbit
          rw [← hbit, decide_eq_true_eq]
          exact hall j' hj'
      · rintro ⟨a, ha, hall⟩
        rw [← hico_0_m, List.mem_map] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        refine ⟨i, hi, fun j' hj' ↦ ?_⟩
        have hj'_v2 : (e.symm j').1 ∈ fastOrderV2 I := by
          rw [← hico_m_mn, List.mem_map]; exact ⟨j', hj', rfl⟩
        rw [fastOrderV2, List.mem_map] at hj'_v2
        obtain ⟨r, hr, hre⟩ := hj'_v2
        have hbit := hadj_iff i (hmem_ico_0_m i hi) j' (hmem_ico_m_mn j' hj')
        rw [← hre, Nat.add_sub_cancel_left, hall r hr] at hbit
        exact decide_eq_true_eq.mp hbit
    by_cases hu : ∃ i ∈ ico 0 I.m, ∀ j ∈ ico I.m (I.m + I.n), G'.Adj i j
    · have hu' : (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) =
          true := huniv_iff.mp hu
      dsimp only [ico] at hu
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu')),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu))]
      simp only [List.map_cons, List.map_nil, List.map_append, List.map_reverse,
        hico_0_m, hico_m_mn]
    · have hu' : (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) =
          false := Bool.eq_false_iff.mpr fun h ↦ hu (huniv_iff.mpr h)
      dsimp only [ico] at hu
      rw [ite_eq_right_iff.mpr (fun h ↦ by rw [h] at hu'; cases hu'),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hu h))]
      rfl

private lemma liftFinList_fastRelabelingPerms_eq (I : BipartiteGraphInput)
    (hnc : I.isComplete = false) :
    (fastRelabelingPerms I).map (liftFinList (I.m + I.n)) =
      (stepSixPerms (I.toSimpleGraph.comap (fastEquiv I hnc).symm) (fastNonNbrs I).length).map
        (List.map (fastEquiv I hnc).symm) := by
  rw [fastRelabelingPerms_eq_stepSix I hnc, List.map_map]
  refine List.map_congr_left fun w' hw' ↦ ?_
  simpa [Function.comp_def, List.map_map] using
    liftFinList_map_val (fun x ↦ ((fastEquiv I hnc).symm x).1)
      (fun x ↦ ((fastEquiv I hnc).symm x).isLt) w'

private lemma two_le_m_of_not_complete (I : BipartiteGraphInput) (hnc : I.isComplete = false)
    (hiso : ∀ v : Fin (I.m + I.n), ¬ I.toSimpleGraph.IsIsolated v) : 2 ≤ I.m := by
  obtain ⟨c₁, hc₁, j₀, hj₀, hbit⟩ := (isComplete_eq_false_iff I).mp hnc
  have hnot_iso : ∀ x : Fin (I.m + I.n), ∃ y, I.toSimpleGraph.Adj x y := fun x ↦ by
    have hx := hiso x; rw [SimpleGraph.IsIsolated] at hx; push Not at hx; exact hx
  obtain ⟨u, hu⟩ := hnot_iso ⟨I.m + j₀, by omega⟩
  have hu1 : u.1 < I.m := by
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only at h1; omega
    · exact h1
  have hune : u.1 ≠ c₁ := fun heq ↦ by
    rcases hu with ⟨h1, _, _⟩ | ⟨_, _, hbit'⟩
    · simp only at h1; omega
    · simp only [Nat.add_sub_cancel_left] at hbit'
      rw [heq, hbit] at hbit'; cases hbit'
  omega

private lemma complete_two_perms_isPermWord (I : BipartiteGraphInput) :
    ∀ w ∈ ([List.range (I.m + I.n),
      (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse]).map
        (liftFinList (I.m + I.n)), w.IsPermWord := by
  intro w hw
  have hlt0 : ∀ x ∈ List.range (I.m + I.n), x < I.m + I.n := fun x hx ↦ List.mem_range.mp hx
  have hlt1 : ∀ x ∈ (List.range I.m).reverse ++
      ((List.range I.n).map (fun j ↦ I.m + j)).reverse, x < I.m + I.n := by
    intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_range, List.mem_map] at hx
    rcases hx with hx | ⟨j, hj, rfl⟩ <;> omega
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact List.isPermWord_iff.mpr ⟨liftFinList_nodup List.nodup_range hlt0,
      fun v ↦ (mem_liftFinList hlt0).mpr (List.mem_range.mpr v.isLt)⟩
  · have hnod1 : ((List.range I.m).reverse ++
        ((List.range I.n).map (fun j ↦ I.m + j)).reverse).Nodup := by
      refine nodup_append_disjoint (List.nodup_reverse.mpr List.nodup_range)
        (List.nodup_reverse.mpr (List.nodup_range.map fun a b h ↦ by omega)) fun x hx₁ hx₂ ↦ ?_
      simp only [List.mem_reverse, List.mem_range, List.mem_map] at hx₁ hx₂
      obtain ⟨j, _, rfl⟩ := hx₂; omega
    refine List.isPermWord_iff.mpr
      ⟨liftFinList_nodup hnod1 hlt1, fun v ↦ (mem_liftFinList hlt1).mpr ?_⟩
    simp only [List.mem_append, List.mem_reverse, List.mem_range, List.mem_map]
    by_cases hv : v.1 < I.m
    · exact Or.inl hv
    · exact Or.inr ⟨v.1 - I.m, by have := v.isLt; omega, by omega⟩

private lemma sublist_or_sublist_rev {α : Type*} {w : List α} {a b : α}
    (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) : [a, b].Sublist w ∨ [b, a].Sublist w := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact Or.inl
        ((List.singleton_sublist.mpr ((List.mem_cons.mp hb).resolve_left hab.symm)).cons_cons x)
    · by_cases hxb : x = b
      · subst hxb
        exact Or.inr
          ((List.singleton_sublist.mpr ((List.mem_cons.mp ha).resolve_left hab)).cons_cons x)
      · exact (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
          ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))).imp
          (List.sublist_cons_of_sublist x) (List.sublist_cons_of_sublist x)

private lemma not_alternatesIn_of_sublists {V : Type*} {L : List (List V)} (hL : L ≠ [])
    (hws : ∀ w ∈ L, w.IsPermWord) {a b : V} (hab : a ≠ b)
    {w₁ w₂ : List V} (hw₁ : w₁ ∈ L) (h₁ : [a, b].Sublist w₁)
    (hw₂ : w₂ ∈ L) (h₂ : [b, a].Sublist w₂) :
    ¬ L.flatten.AlternatesIn a b := by
  rw [List.alternatesIn_flatten_iff hL hws hab]
  rintro (h | h)
  · exact (hws w₂ hw₂).not_sublist_rev_of_sublist (h w₂ hw₂) h₂
  · exact (hws w₁ hw₁).not_sublist_rev_of_sublist (h w₁ hw₁) h₁

private lemma complete_two_perms_represents (I : BipartiteGraphInput) (hc : I.isComplete = true) :
    I.toSimpleGraph.WordRepresents
      (([List.range (I.m + I.n),
        (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse]).map
          (liftFinList (I.m + I.n))).flatten := by
  let w0 := liftFinList (I.m + I.n) (List.range (I.m + I.n))
  let w1 := liftFinList (I.m + I.n)
    ((List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse)
  let ws : Fin 2 → List (Fin (I.m + I.n)) := fun i ↦ if i.1 = 0 then w0 else w1
  have hws : ∀ i, (ws i).IsPermWord := fun i ↦ by
    fin_cases i
    · exact complete_two_perms_isPermWord I w0 (by simp [w0])
    · exact complete_two_perms_isPermWord I w1 (by simp [w1])
  have hflat : (([List.range (I.m + I.n),
      (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse]).map
        (liftFinList (I.m + I.n))).flatten = (List.ofFn ws).flatten := by
    simp [ws, w0, w1, List.ofFn_succ]
  rw [hflat]
  have hcomplete : ∀ i < I.m, ∀ j < I.n, I.adjBit i j = true := by
    simpa [BipartiteGraphInput.isComplete] using hc
  let L₁ := (List.finRange (I.m + I.n)).filter (fun x : Fin (I.m + I.n) ↦ decide (x.1 < I.m))
  let L₂ := (List.finRange (I.m + I.n)).filter (fun x : Fin (I.m + I.n) ↦ decide (I.m ≤ x.1))
  have hfl1 : (List.range (I.m + I.n)).filter (fun k ↦ decide (k < I.m)) = List.range I.m := by
    simpa using list_range_filter_ico (N := I.m + I.n) (Nat.zero_le I.m) (by omega)
  have hfl2 : (List.range (I.m + I.n)).filter (fun k ↦ decide (I.m ≤ k)) =
      (List.range I.n).map (I.m + ·) := by
    have hcongr : (List.range (I.m + I.n)).filter (fun k ↦ decide (I.m ≤ k)) =
        (List.range (I.m + I.n)).filter (fun k ↦ decide (I.m ≤ k ∧ k < I.m + I.n)) :=
      List.filter_congr fun k hk ↦ by rw [List.mem_range] at hk; simp [hk]
    rw [hcongr, list_range_filter_ico (le_self_add) (le_refl _), Nat.add_sub_cancel_left]
  have hfin : (List.finRange (I.m + I.n)).map Fin.val = List.range (I.m + I.n) :=
    List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
  have hL₁_val : L₁.map Fin.val = List.range I.m := by
    rw [← list_filter_map_eq_filter Fin.val (fun k ↦ decide (k < I.m)), hfin, hfl1]
  have hL₂_val : L₂.map Fin.val = (List.range I.n).map (I.m + ·) := by
    rw [← list_filter_map_eq_filter Fin.val (fun k ↦ decide (I.m ≤ k)), hfin, hfl2]
  have hw0_eq : w0 = L₁ ++ L₂ := by
    apply List.map_injective_iff.mpr Fin.val_injective
    have hlt0 : ∀ x ∈ List.range (I.m + I.n), x < I.m + I.n := fun x hx ↦ List.mem_range.mp hx
    rw [liftFinList_of_lt hlt0, List.map_append, hL₁_val, hL₂_val]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_append, List.length_range, List.length_map] at hk₁ hk₂
    by_cases hk : k < I.m
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_range, List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_range, List.getElem_map,
        List.getElem_range]
      simp; omega
  have hw1_eq : w1 = L₁.reverse ++ L₂.reverse := by
    apply List.map_injective_iff.mpr Fin.val_injective
    have hlt1 : ∀ x ∈ (List.range I.m).reverse ++
        ((List.range I.n).map (fun j ↦ I.m + j)).reverse, x < I.m + I.n := by
      intro x hx
      simp only [List.mem_append, List.mem_reverse, List.mem_range, List.mem_map] at hx
      rcases hx with hx | ⟨j, hj, rfl⟩ <;> omega
    rw [liftFinList_of_lt hlt1, List.map_append, List.map_reverse, List.map_reverse,
      hL₁_val, hL₂_val]
  have hmem_L₁ : ∀ x : Fin (I.m + I.n), x ∈ L₁ ↔ x.1 < I.m := by simp [L₁]
  have hmem_L₂ : ∀ x : Fin (I.m + I.n), x ∈ L₂ ↔ I.m ≤ x.1 := by simp [L₂]
  have hL_ne : List.ofFn ws ≠ [] := by rw [← List.length_pos_iff, List.length_ofFn]; omega
  have hL_ws : ∀ w ∈ List.ofFn ws, w.IsPermWord := List.forall_mem_ofFn_iff.mpr hws
  have hw0_mem : ws 0 ∈ List.ofFn ws := List.mem_ofFn.mpr ⟨0, rfl⟩
  have hw1_mem : ws 1 ∈ List.ofFn ws := List.mem_ofFn.mpr ⟨1, rfl⟩
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ws 0, hw0_mem, (hws 0).2 v⟩, fun a b hab ↦ ?_⟩
  have hcross : ∀ {x y : Fin (I.m + I.n)}, x.1 < I.m → I.m ≤ y.1 →
      I.toSimpleGraph.Adj x y ∧ (List.ofFn ws).flatten.AlternatesIn x y := by
    intro x y hx hy
    have hne : x ≠ y := fun h ↦ by omega
    refine ⟨Or.inl ⟨hx, hy, hcomplete x.1 hx (y.1 - I.m) (by have := y.isLt; omega)⟩, ?_⟩
    rw [List.alternatesIn_flatten_ofFn_iff (by omega) hws hne]
    refine Or.inl fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · simp only [ws, ↓reduceIte, hw0_eq]
      exact (List.singleton_sublist.mpr ((hmem_L₁ x).mpr hx)).append
        (List.singleton_sublist.mpr ((hmem_L₂ y).mpr hy))
    · simp only [ws, hw1_eq]
      exact (List.singleton_sublist.mpr (List.mem_reverse.mpr ((hmem_L₁ x).mpr hx))).append
        (List.singleton_sublist.mpr (List.mem_reverse.mpr ((hmem_L₂ y).mpr hy)))
    · omega
  have hsame : ∀ {x y : Fin (I.m + I.n)}, x ≠ y →
      ((x.1 < I.m ∧ y.1 < I.m) ∨ (I.m ≤ x.1 ∧ I.m ≤ y.1)) →
      ¬ I.toSimpleGraph.Adj x y ∧ ¬ (List.ofFn ws).flatten.AlternatesIn x y := by
    intro x y hne hpart
    refine ⟨fun hadj ↦ ?_, fun halt ↦ ?_⟩
    · rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
        rcases hpart with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
    · have hkill : ∀ {S : List (Fin (I.m + I.n))}, x ∈ S → y ∈ S →
          (∀ {l : List (Fin (I.m + I.n))}, l.Sublist S → l.Sublist (ws 0)) →
          (∀ {l : List (Fin (I.m + I.n))}, l.Sublist S.reverse → l.Sublist (ws 1)) → False := by
        intro S hxS hyS hl0 hl1
        rcases sublist_or_sublist_rev hxS hyS hne with hsub | hsub
        · exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw0_mem (hl0 hsub) hw1_mem
            (hl1 (List.reverse_sublist.mpr hsub)) halt
        · exact not_alternatesIn_of_sublists hL_ne hL_ws hne hw1_mem
            (hl1 (List.reverse_sublist.mpr hsub)) hw0_mem (hl0 hsub) halt
      rcases hpart with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hkill ((hmem_L₁ x).mpr hx) ((hmem_L₁ y).mpr hy)
          (fun h ↦ h.trans (by simp [ws, hw0_eq])) (fun h ↦ h.trans (by simp [ws, hw1_eq]))
      · exact hkill ((hmem_L₂ x).mpr hx) ((hmem_L₂ y).mpr hy)
          (fun h ↦ h.trans (by simp [ws, hw0_eq])) (fun h ↦ h.trans (by simp [ws, hw1_eq]))
  by_cases ha : a.1 < I.m <;> by_cases hb : b.1 < I.m
  · exact iff_of_false (hsame hab (Or.inl ⟨ha, hb⟩)).1 (hsame hab (Or.inl ⟨ha, hb⟩)).2
  · exact iff_of_true (hcross ha (by omega)).1 (hcross ha (by omega)).2
  · exact iff_of_true (hcross hb (by omega)).1.symm (hcross hb (by omega)).2.symm
  · exact iff_of_false (hsame hab (Or.inr ⟨by omega, by omega⟩)).1
      (hsame hab (Or.inr ⟨by omega, by omega⟩)).2

private lemma liftFinList_fastRelabelingPerms_isPermWord (I : BipartiteGraphInput)
    (hiso : ∀ v : Fin (I.m + I.n), ¬ I.toSimpleGraph.IsIsolated v) :
    ∀ w ∈ (fastRelabelingPerms I).map (liftFinList (I.m + I.n)), w.IsPermWord := by
  by_cases hc : I.isComplete
  · rw [fastRelabelingPerms_of_complete I hc]; exact complete_two_perms_isPermWord I
  · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
    rw [liftFinList_fastRelabelingPerms_eq I hnc]
    intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact (stepSixPerms_isPermWord _ _ (two_le_m_of_not_complete I hnc hiso) hw').map_equiv
      (fastEquiv I hnc).symm

private lemma liftFinList_fastRelabelingPerms_represents (I : BipartiteGraphInput)
    (hiso : ∀ v : Fin (I.m + I.n), ¬ I.toSimpleGraph.IsIsolated v) :
    I.toSimpleGraph.WordRepresents
      ((fastRelabelingPerms I).map (liftFinList (I.m + I.n))).flatten := by
  by_cases hc : I.isComplete
  · rw [fastRelabelingPerms_of_complete I hc]; exact complete_two_perms_represents I hc
  · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
    rw [liftFinList_fastRelabelingPerms_eq I hnc]
    let e := fastEquiv I hnc
    let k₁ := (fastNonNbrs I).length
    let G' := I.toSimpleGraph.comap e.symm
    let iso : G' ≃g I.toSimpleGraph := ⟨e.symm, Iff.rfl⟩
    have hm : 2 ≤ I.m := two_le_m_of_not_complete I hnc hiso
    have hprops := fastBaseOrder_props I hnc
    have ⟨_, hm1, hl1⟩ := fastOrderV1_props I hnc
    have ⟨_, hm2, hl2⟩ := fastV2List_props I
    have ⟨_, hm_nbrs, hpw_nbrs⟩ := fastNbrs_props I
    have he_lt : ∀ x : Fin (I.m + I.n), (e.symm x).1 < I.m ↔ x.1 < I.m := fun x ↦ by
      rw [fastEquiv_symm_val I hnc x]
      by_cases hx : x.1 < I.m
      · simp only [hx, iff_true]
        refine (hm1 _).mp ?_
        simp only [fastBaseOrder]
        rw [List.getElem_append_left (by omega)]
        exact List.getElem_mem _
      · simp only [hx, iff_false, not_lt]
        have hmem : (fastBaseOrder I)[x.1]'(x.isLt.trans_eq hprops.2.2.symm) ∈ fastOrderV2 I := by
          simp only [fastBaseOrder]
          rw [List.getElem_append_right (by omega)]
          exact List.getElem_mem _
        rw [fastOrderV2, List.mem_map] at hmem
        obtain ⟨j, _, hj⟩ := hmem; omega
    have hbip' : G'.IsBipartiteWith
        {i : Fin (I.m + I.n) | i.1 < I.m} {j : Fin (I.m + I.n) | I.m ≤ j.1} := by
      refine ⟨Set.disjoint_left.mpr fun _ (h1 : _ < I.m) (h2 : I.m ≤ _) ↦ by omega,
        fun u v huv ↦ ?_⟩
      rcases I.toSimpleGraph_isBipartiteWith.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine Or.inl ⟨(he_lt u).mp hu, show I.m ≤ v.1 from ?_⟩
        by_contra hlt
        have hv' : (e.symm v).1 < I.m := (he_lt v).mpr (by omega)
        exact absurd hv' (by simpa using hv)
      · refine Or.inr ⟨show I.m ≤ u.1 from ?_, (he_lt v).mp hv⟩
        by_contra hlt
        have hu' : (e.symm u).1 < I.m := (he_lt u).mpr (by omega)
        exact absurd hu' (by simpa using hu)
    have hiso' : ∀ i, ¬ G'.IsIsolated i := fun i h ↦
      hiso (e.symm i) fun y hy ↦ h (e y) (by simpa [G'] using hy)
    have h0_eq : (e.symm ⟨0, by omega⟩).1 = fastC1 I := by
      rw [fastEquiv_symm_val I hnc ⟨0, by omega⟩]
      simp only [fastBaseOrder, fastOrderV1, List.cons_append, List.getElem_cons_zero]
    have h0 : ∀ j : Fin (I.m + I.n), I.m ≤ j.1 →
        (j.1 < I.m + k₁ ↔ ¬ G'.Adj ⟨0, by omega⟩ j) := by
      intro j hj
      have hj2 : I.m ≤ (e.symm j).1 := by
        by_contra hlt; exact absurd ((he_lt j).mp (by omega)) (by omega)
      have h0_lt : (e.symm ⟨0, by omega⟩).1 < I.m := by rw [h0_eq]; exact (fastC1_spec I hnc).1
      have hadj_j : G'.Adj ⟨0, by omega⟩ j ↔
          I.adjBit (fastC1 I) ((e.symm j).1 - I.m) = true := by
        simp only [G', SimpleGraph.comap_adj, BipartiteGraphInput.toSimpleGraph, h0_eq]
        exact ⟨fun h ↦ h.elim (fun ⟨_, _, hb⟩ ↦ hb) (fun ⟨h1, _, _⟩ ↦ by omega),
          fun h ↦ Or.inl ⟨(fastC1_spec I hnc).1, hj2, h⟩⟩
      rw [hadj_j, fastEquiv_symm_val I hnc j]
      simp only [fastBaseOrder]
      rw [List.getElem_append_right (by omega)]
      simp only [hl1, fastOrderV2, List.getElem_map, Nat.add_sub_cancel_left]
      by_cases hjk : j.1 < I.m + k₁
      · simp only [hjk, true_iff]
        have hjk' : j.1 - I.m < (fastNonNbrs I).length := by dsimp only [k₁] at hjk; omega
        have hmem_eq : (fastV2List I)[j.1 - I.m]'(by rw [hl2]; have := j.isLt; omega) =
            (fastNonNbrs I)[j.1 - I.m]'hjk' :=
          List.getElem_append_left (as := fastNonNbrs I) (bs := fastNbrs I) hjk'
        have hmem : (fastV2List I)[j.1 - I.m]'(by rw [hl2]; have := j.isLt; omega) ∈
            fastNonNbrs I := by
          rw [hmem_eq]; exact List.getElem_mem _
        exact Bool.eq_false_iff.mp (((fastNonNbrs_props I).2 _).mp hmem |>.2)
      · simp only [hjk, false_iff, not_not]
        have hlt_len : (fastNonNbrs I).length ≤ j.1 - I.m := by dsimp only [k₁] at hjk; omega
        have hmem_eq : (fastV2List I)[j.1 - I.m]'(by rw [hl2]; have := j.isLt; omega) =
            (fastNbrs I)[j.1 - I.m - k₁]'(by
              have hlen_v2 : (fastV2List I).length = k₁ + (fastNbrs I).length := by
                simp [fastV2List, k₁]
              have := j.isLt; omega) :=
          List.getElem_append_right (as := fastNonNbrs I) (bs := fastNbrs I) hlt_len
        have hmem : (fastV2List I)[j.1 - I.m]'(by rw [hl2]; have := j.isLt; omega) ∈
            fastNbrs I := by
          rw [hmem_eq]; exact List.getElem_mem _
        exact (hm_nbrs _).mp hmem |>.2
    have hdeg : ∀ p q : Fin (I.m + I.n), I.m + k₁ ≤ q.1 → q.1 < p.1 →
        G'.degree p ≤ G'.degree q := by
      intro p q hqk hqp
      have hdeg_eq : ∀ r : Fin (I.m + I.n), G'.degree r = I.toSimpleGraph.degree (e.symm r) :=
        fun r ↦ by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          exact Fintype.card_congr (iso.mapNeighborSet r)
      rw [hdeg_eq p, hdeg_eq q]
      have hlen_v2 : (fastV2List I).length = k₁ + (fastNbrs I).length := by simp [fastV2List, k₁]
      have hidx_q : q.1 - I.m - k₁ < (fastNbrs I).length := by have := q.isLt; omega
      have hidx_p : p.1 - I.m - k₁ < (fastNbrs I).length := by have := p.isLt; omega
      have hp_lt := (hm_nbrs _).mp (List.getElem_mem hidx_p) |>.1
      have hq_lt := (hm_nbrs _).mp (List.getElem_mem hidx_q) |>.1
      have he_nbr : ∀ (r : Fin (I.m + I.n)) (hr : I.m + k₁ ≤ r.1)
          (hr_idx : r.1 - I.m - k₁ < (fastNbrs I).length),
          e.symm r = ⟨I.m + (fastNbrs I)[r.1 - I.m - k₁]'hr_idx, by
            have := (hm_nbrs _).mp (List.getElem_mem hr_idx) |>.1; omega⟩ := by
        intro r hr hr_idx
        apply Fin.ext
        have h1 : (e.symm r).1 = (fastOrderV2 I)[r.1 - (fastOrderV1 I).length]'(by
            rw [fastOrderV2, List.length_map, hl2]; have := r.isLt; omega) :=
          (fastEquiv_symm_val I hnc r).trans
            (List.getElem_append_right (as := fastOrderV1 I) (bs := fastOrderV2 I) (by omega))
        have h2 : (fastOrderV2 I)[r.1 - (fastOrderV1 I).length]'(by
            rw [fastOrderV2, List.length_map, hl2]; have := r.isLt; omega) =
            I.m + (fastV2List I)[r.1 - (fastOrderV1 I).length]'(by
              rw [hl2]; have := r.isLt; omega) :=
          List.getElem_map (l := fastV2List I) (f := fun j ↦ I.m + j)
        have h3 : (fastV2List I)[r.1 - (fastOrderV1 I).length]'(by
            rw [hl2]; have := r.isLt; omega) =
            (fastNbrs I)[r.1 - (fastOrderV1 I).length - (fastNonNbrs I).length]'(by omega) :=
          List.getElem_append_right (as := fastNonNbrs I) (bs := fastNbrs I) (by omega)
        have h4 : (fastNbrs I)[r.1 - (fastOrderV1 I).length - (fastNonNbrs I).length]'(by
            omega) = (fastNbrs I)[r.1 - I.m - k₁]'hr_idx := by
          congr 1; omega
        exact h1.trans (h2.trans (congrArg (I.m + ·) (h3.trans h4)))
      have hep := he_nbr p (by omega) hidx_p
      have heq := he_nbr q hqk hidx_q
      rw [hep, heq, ← countP_adjBit_eq_degree I hp_lt, ← countP_adjBit_eq_degree I hq_lt]
      exact (List.pairwise_iff_getElem.mp hpw_nbrs) _ _ hidx_q hidx_p (by omega)
    have hrep' := stepSixPerms_represents_of_degree_antitone G' k₁ hm hbip' hiso' h0 hdeg
    have hflat : ((stepSixPerms G' k₁).map (List.map e.symm)).flatten =
        (stepSixPerms G' k₁).flatten.map e.symm := by
      clear hrep'
      induction stepSixPerms G' k₁ with
      | nil => rfl
      | cons w ws ih =>
        rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
    rw [hflat]
    exact (iso.wordRepresents_iff _).mpr hrep'

/-- Every word in `computableRelabelingPerms m n G` is a permutation word over `Fin (m + n)`. -/
theorem computableRelabelingPerms_isPermWord {m n : ℕ} (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1})
    (hiso : ∀ v : Fin (m + n), ¬ G.IsIsolated v) {w : List (Fin (m + n))}
    (hw : w ∈ computableRelabelingPerms m n G) : w.IsPermWord := by
  let I := BipartiteGraphInput.ofSimpleGraph m n G
  have hG : I.toSimpleGraph = G := BipartiteGraphInput.toSimpleGraph_ofSimpleGraph G hbip
  have hisoI : ∀ v : Fin (I.m + I.n), ¬ I.toSimpleGraph.IsIsolated v := by
    change ∀ v : Fin (m + n), ¬ I.toSimpleGraph.IsIsolated v
    rwa [hG]
  exact liftFinList_fastRelabelingPerms_isPermWord I hisoI w hw

/-- The word `computableRelabelingWord m n G` produced by the $O(mn)$ relabeling algorithm
represents `G`. -/
theorem computableRelabelingWord_represents {m n : ℕ} (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1})
    (hiso : ∀ v : Fin (m + n), ¬ G.IsIsolated v) :
    G.WordRepresents (computableRelabelingWord m n G) := by
  let I := BipartiteGraphInput.ofSimpleGraph m n G
  have hG : I.toSimpleGraph = G := BipartiteGraphInput.toSimpleGraph_ofSimpleGraph G hbip
  have hisoI : ∀ v : Fin (I.m + I.n), ¬ I.toSimpleGraph.IsIsolated v := by
    change ∀ v : Fin (m + n), ¬ I.toSimpleGraph.IsIsolated v
    rwa [hG]
  have hrep := liftFinList_fastRelabelingPerms_represents I hisoI
  change G.WordRepresents ((fastRelabelingPerms I).map (liftFinList (m + n))).flatten
  rwa [← hG]

private lemma length_flatMap_ite_singleton {α β : Type*} (l : List α) (p : α → Bool)
    (body : α → β) :
    (l.flatMap fun a ↦ if p a then [body a] else []).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.countP_cons]
    cases p x <;> simp [ih]

private lemma countP_not_add_countP {α : Type*} (l : List α) (q : α → Bool) :
    l.countP (fun a ↦ !(q a)) + l.countP q = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hqx : q x <;> simp [hqx] <;> omega

theorem one_le_fastRelabelingPerms_length (I : BipartiteGraphInput) :
    1 ≤ (fastRelabelingPerms I).length := by
  by_cases hc : I.isComplete
  · rw [fastRelabelingPerms_of_complete I hc]; simp
  · rw [fastRelabelingPerms_of_not_complete I (Bool.eq_false_iff.mpr hc)]; simp

theorem fastRelabelingPerms_length_le_max (I : BipartiteGraphInput) :
    (fastRelabelingPerms I).length ≤ max I.m 2 := by
  by_cases hc : I.isComplete
  · rw [fastRelabelingPerms_of_complete I hc]; simp
  · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
    have hprops := fastOrderV1_props I hnc
    rw [fastRelabelingPerms_of_not_complete I hnc]
    let univCond := fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j
    have hneg : ∀ a, ((fastV2List I).reverse.any (fun j ↦ !(I.adjBit a j))) = !(univCond a) :=
      fun a ↦ Bool.eq_iff_iff.mpr (by simp [univCond, List.any_eq_true])
    have hcount_add := countP_not_add_countP (fastOrderV1 I).tail univCond
    have huniv_le :
        (if (fastOrderV1 I).any univCond then [fastOrderV1 I ++ (fastOrderV2 I).reverse]
         else []).length ≤ (fastOrderV1 I).tail.countP univCond := by
      by_cases hu : (fastOrderV1 I).any univCond
      · simp only [hu, ↓reduceIte, List.length_singleton]
        obtain ⟨a, ha, hall⟩ := List.any_eq_true.mp hu
        rw [fastOrderV1] at ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exfalso
          obtain ⟨j, hj, hbit⟩ := (fastC1_spec I hnc).2
          have hall' := List.all_eq_true.mp hall _ ((fastV2List_props I).2.1 _ |>.mpr hj)
          rw [hbit] at hall'; cases hall'
        · exact List.countP_pos_iff.mpr ⟨a, by simpa [fastOrderV1] using ha', hall⟩
      · simp [hu]
    have htl_len : (fastOrderV1 I).tail.length = I.m - 1 := by rw [List.length_tail, hprops.2.2]
    have hm1 : 1 ≤ I.m := by have := (fastC1_spec I hnc).1; omega
    simp only [List.length_cons, List.length_append, length_flatMap_ite_singleton]
    simp_rw [hneg]
    have hle_m :
        (fastOrderV1 I).tail.countP (fun a ↦ !(univCond a)) + 1 +
          (if (fastOrderV1 I).any univCond then
            [fastOrderV1 I ++ (fastOrderV2 I).reverse] else []).length ≤ I.m := by omega
    exact hle_m.trans (le_max_left _ _)

theorem fastRelabelingPerms_length_le (I : BipartiteGraphInput) (hm : 2 ≤ I.m) :
    (fastRelabelingPerms I).length ≤ I.m := by
  simpa [max_eq_left hm] using fastRelabelingPerms_length_le_max I

theorem fastRelabelingPerms_length_le_max_sub_add (I : BipartiteGraphInput) :
    let k := (List.range I.m).countP fun i ↦ (List.range I.n).all fun j ↦ I.adjBit i j
    (fastRelabelingPerms I).length ≤ max (I.m - k + 1) 2 := by
  intro k
  by_cases hc : I.isComplete
  · rw [fastRelabelingPerms_of_complete I hc]; simp
  · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
    have hprops := fastOrderV1_props I hnc
    have hm1 : 1 ≤ I.m := by have := (fastC1_spec I hnc).1; omega
    let univCond := fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j
    have huniv_equiv : ∀ a, univCond a = (List.range I.n).all fun j ↦ I.adjBit a j := fun a ↦
      Bool.eq_iff_iff.mpr (by simp [univCond, List.all_eq_true, (fastV2List_props I).2.1])
    have hcount_univ : (fastOrderV1 I).tail.countP univCond = k := by
      have hsum : (fastOrderV1 I).countP univCond =
          (if univCond (fastC1 I) then 1 else 0) + (fastOrderV1 I).tail.countP univCond := by
        rw [fastOrderV1, List.countP_cons]
        cases h0 : univCond (fastC1 I) <;> simp [List.tail_cons, Nat.add_comm]
      have hc1_false : univCond (fastC1 I) = false := by
        rw [huniv_equiv]
        obtain ⟨j, hj, hbit⟩ := (fastC1_spec I hnc).2
        exact Bool.eq_false_iff.mpr fun h ↦ by
          have := List.all_eq_true.mp h j (List.mem_range.mpr hj); rw [hbit] at this; cases this
      have hperm : (fastOrderV1 I).Perm (List.range I.m) := by
        refine List.perm_iff_count.mpr fun x ↦ ?_
        rw [List.Nodup.count hprops.1, List.Nodup.count List.nodup_range]
        by_cases hx : x ∈ fastOrderV1 I
        · simp [hx, List.mem_range.mpr ((hprops.2.1 x).mp hx)]
        · have hx' : x ∉ List.range I.m := fun h ↦ hx ((hprops.2.1 x).mpr (List.mem_range.mp h))
          simp [hx, hx']
      rw [hc1_false] at hsum
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsum
      rw [← hsum, hperm.countP_eq _]
      congr 1; ext a; exact huniv_equiv a
    rw [fastRelabelingPerms_of_not_complete I hnc]
    have hneg : ∀ a, ((fastV2List I).reverse.any (fun j ↦ !(I.adjBit a j))) = !(univCond a) :=
      fun a ↦ Bool.eq_iff_iff.mpr (by simp [univCond, List.any_eq_true])
    have hcount_split := countP_not_add_countP (fastOrderV1 I).tail univCond
    have htl_len : (fastOrderV1 I).tail.length = I.m - 1 := by rw [List.length_tail, hprops.2.2]
    have huniv_le :
        (if (fastOrderV1 I).any univCond then [fastOrderV1 I ++ (fastOrderV2 I).reverse]
         else []).length ≤ 1 := by split_ifs <;> simp
    simp only [List.length_cons, List.length_append, length_flatMap_ite_singleton]
    simp_rw [hneg]
    have htotal :
        (fastOrderV1 I).tail.countP (fun a ↦ !(univCond a)) + 1 +
          (if (fastOrderV1 I).any univCond then
            [fastOrderV1 I ++ (fastOrderV2 I).reverse] else []).length ≤ I.m - k + 1 := by omega
    exact htotal.trans (le_max_left _ _)

theorem computableRelabelingPerms_isPermKRepresentable {m n : ℕ}
    (G : SimpleGraph (Fin (m + n))) [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith {i : Fin (m + n) | i.1 < m} {j : Fin (m + n) | m ≤ j.1})
    (hiso : ∀ v : Fin (m + n), ¬ G.IsIsolated v) :
    G.IsPermKRepresentable (computableRelabelingPerms m n G).length := by
  let L := computableRelabelingPerms m n G
  have h1 : 1 ≤ L.length := by
    simpa [L, computableRelabelingPerms] using
      one_le_fastRelabelingPerms_length (BipartiteGraphInput.ofSimpleGraph m n G)
  refine ⟨h1, fun i ↦ L[i.1]'i.isLt, fun i ↦ ?_, ?_⟩
  · exact computableRelabelingPerms_isPermWord G hbip hiso (List.getElem_mem _)
  · have hofFn : List.ofFn (fun i : Fin L.length ↦ L[i.1]'i.isLt) = L :=
      List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
    rw [hofFn]
    exact computableRelabelingWord_represents G hbip hiso

theorem computableRelabelingPerms_length_le_max {m n : ℕ} (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj] :
    (computableRelabelingPerms m n G).length ≤ max m 2 := by
  change ((fastRelabelingPerms (BipartiteGraphInput.ofSimpleGraph m n G)).map
    (liftFinList (m + n))).length ≤ max m 2
  rw [List.length_map]
  exact fastRelabelingPerms_length_le_max (BipartiteGraphInput.ofSimpleGraph m n G)

theorem computableRelabelingPerms_length_le {m n : ℕ} (G : SimpleGraph (Fin (m + n)))
    [DecidableRel G.Adj] (hm : 2 ≤ m) :
    (computableRelabelingPerms m n G).length ≤ m := by
  simpa [max_eq_left hm] using computableRelabelingPerms_length_le_max G

end ComputableAlgorithm

end Papers.arxiv_2109_03458
