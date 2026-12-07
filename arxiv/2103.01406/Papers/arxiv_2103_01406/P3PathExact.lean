module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3Path

/-!
# The Secure Domination Number of $P_3 \mathbin{\square} P_n$

Exact classification of minimum secure dominating sets on $P_3 \mathbin{\square} P_m$
($1 \le m \le 19$) and complete determination of the secure domination number
$\gamma_s(P_3 \mathbin{\square} P_n)$ for all $n \ge 2$, formalized in Lean with standard Lean
axioms.

## Main declarations

- **Small-grid column classification**: `checkM0ZeroGo`, `vecOfList`, `checkColsList`,
  `validPathCols`, `mem_validPathCols_of_card_eq_succ`,
  `colFinset_ends_of_card_eq_succ_seven_or_nine`.
- **Exact small values and index-shift witnesses**:
  `secureDominationNumber_pathGraph_three_boxProd_pathGraph_eight`,
  `secureDominationNumber_pathGraph_three_boxProd_pathGraph_nine`,
  `secureDominationNumber_pathGraph_three_boxProd_pathGraph_ten`.
- **Main theorem**: `secureDominationNumber_pathGraph_three_boxProd_pathGraph`.

## Source correspondence

- Section 6 (`\label{secp3pn}`): `\label{thm-P3Pn}` (`sdresultsels.tex`, lines 438–449).

## Formalization notes

- **`\label{thm-P3Pn}` (`n = 8, 9, 10` index shift)**: In `arXiv:2103.01406v2`, Theorem
  `\label{thm-P3Pn}` (lines 438–440) states $\gamma_s(P_3 \mathbin{\square} P_n) = n + 1$ for
  $n \le 8$ or $n = 10$, and $n + 2$ for $n = 9$ or $n \ge 11$ (a 1-off index shift). In fact:
  - $\gamma_s(P_3 \mathbin{\square} P_8) = 10 = 8 + 2$
    (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_eight`),
  - $\gamma_s(P_3 \mathbin{\square} P_9) = 10 = 9 + 1$
    (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_nine`, witnessed by
    `finsetOfCols ![2, 5, 0, 2, 5, 2, 0, 5, 2]`),
  - $\gamma_s(P_3 \mathbin{\square} P_{10}) = 12 = 10 + 2$
    (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_ten`),
  and in general $\gamma_s(P_3 \mathbin{\square} P_n) = n + 1$ for $2 \le n \le 7$ or $n = 9$, and
  $n + 2$ for $n = 8$ or $n \ge 10$
  (`secureDominationNumber_pathGraph_three_boxProd_pathGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Certified Enumeration of Size-`(m + 1)` Secure Dominating Sets for `1 ≤ m ≤ 19` -/

section CertifiedSmallLists

/-- Reads a `List (Fin 8)` as a `Fin m → Fin 8` column-mask profile (defaulting to `0`). -/
def vecOfList {m : ℕ} (l : List (Fin 8)) : Fin m → Fin 8 :=
  fun i ↦ l.getD i.val 0

/-- Bitwise check that all three rows of a column with mask `cur` are covered by `cur` (including
vertical neighbors in `pathGraph 3`) or horizontal neighbor masks `prev`, `next`. -/
def colDomOk (prev cur next : Fin 8) : Bool :=
  ((prev.val ||| cur.val ||| (cur.val <<< 1) ||| (cur.val >>> 1) ||| next.val) &&& 7) == 7

/-- Fast `O(m)` necessary domination check on a column-mask list `l` on `pathGraph 3 □ pathGraph m`
used to short-circuit before running `checkColsSecure`. -/
def listPathDomOk (l : List (Fin 8)) : Bool :=
  (List.range l.length).all fun i ↦
    colDomOk (if i = 0 then 0 else l.getD (i - 1) 0) (l.getD i 0) (l.getD (i + 1) 0)

private lemma colDomOk_iff (prev cur next : Fin 8) :
    colDomOk prev cur next = true ↔
      ∀ r : Fin 3, maskMem cur r = true ∨
        (∃ r' ∈ rowNeighbors r, maskMem cur r' = true) ∨
        maskMem prev r = true ∨ maskMem next r = true := by
  revert prev cur next; decide

private lemma listPathDomOk_ofFn {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hdom : (pathGraph 3 □ pathGraph m).IsDominatingSet (S : Set (Fin 3 × Fin m))) :
    listPathDomOk (List.ofFn (colMask S)) = true := by
  simp only [listPathDomOk, List.length_ofFn, List.all_eq_true, List.mem_range]
  intro i hi
  rw [colDomOk_iff]
  intro r
  have hcur : (List.ofFn (colMask S)).getD i 0 = colMask S ⟨i, hi⟩ := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hcur]
  by_cases hrS : (r, ⟨i, hi⟩) ∈ S
  · exact Or.inl (by rw [maskMem_colMask]; exact decide_eq_true hrS)
  · obtain ⟨⟨r', c'⟩, hwS, hadj⟩ := hdom (r, ⟨i, hi⟩) hrS
    have hwS' : (r', c') ∈ S := Finset.mem_coe.mp hwS
    rcases boxProd_adj.mp hadj with ⟨hr_adj, hc_eq⟩ | ⟨hc_adj, hr_eq⟩
    · dsimp only at hr_adj hc_eq; subst hc_eq
      exact Or.inr (Or.inl ⟨r', mem_rowNeighbors_iff.mpr hr_adj,
        by rw [maskMem_colMask]; exact decide_eq_true hwS'⟩)
    · dsimp only at hc_adj hr_eq; subst hr_eq
      have hc'_lt := c'.isLt
      rw [pathGraph_adj] at hc_adj
      rcases hc_adj with hnext | hprev
      · dsimp only at hnext
        have hi1 : i + 1 < m := by omega
        have hnx : (List.ofFn (colMask S)).getD (i + 1) 0 = colMask S c' := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            dite_eq_left_of_eq_true (eq_true hi1), Option.getD_some]
          congr 1; ext; dsimp; omega
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [hnx, maskMem_colMask]
        exact decide_eq_true hwS'
      · dsimp only at hprev
        have hi0 : i ≠ 0 := by omega
        have hpr : (if i = 0 then (0 : Fin 8) else (List.ofFn (colMask S)).getD (i - 1) 0) =
            colMask S c' := by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : i - 1 < m)),
            Option.getD_some]
          congr 1; ext; dsimp; omega
        refine Or.inr (Or.inr (Or.inl ?_))
        rw [hpr, maskMem_colMask]
        exact decide_eq_true hwS'

/-- Pure-bitwise popcount on `Fin 8` (identical to `maskCard`, avoiding `Matrix.vecCons`). -/
def fastMaskCard (x : Fin 8) : ℕ :=
  (x.val &&& 1) + ((x.val >>> 1) &&& 1) + ((x.val >>> 2) &&& 1)

private lemma fastMaskCard_eq (x : Fin 8) : fastMaskCard x = maskCard x := by
  revert x; decide

/-- Pure-`ℕ` neighbor list of `(r, c)` in the `3 × m` grid `pathGraph 3 □ pathGraph m`. -/
def natGridNb (m r c : ℕ) : List (ℕ × ℕ) :=
  (match r with | 0 => [(1, c)] | 1 => [(0, c), (2, c)] | _ => [(1, c)]) ++
    (if 0 < c then [(r, c - 1)] else []) ++
    (if c + 1 < m then [(r, c + 1)] else [])

lemma natGridNb_def (m r c : ℕ) :
    natGridNb m r c =
      (match r with | 0 => [(1, c)] | 1 => [(0, c), (2, c)] | _ => [(1, c)]) ++
        (if 0 < c then [(r, c - 1)] else []) ++
        (if c + 1 < m then [(r, c + 1)] else []) := rfl

lemma natGridNb_bounds {m r c : ℕ} (hr : r < 3) (hc : c < m) {p : ℕ × ℕ}
    (hp : p ∈ natGridNb m r c) : p.1 < 3 ∧ p.2 < m := by
  rcases p with ⟨r', c'⟩
  simp only [natGridNb, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      simp at hp <;> omega
  · by_cases h : 0 < c
    · simp [h] at hp; omega
    · simp [h] at hp
  · by_cases h : c + 1 < m
    · simp [h] at hp; omega
    · simp [h] at hp

lemma mem_natGridNb_iff {m : ℕ} {r₁ r₂ : Fin 3} {c₁ c₂ : Fin m} :
    (r₂.val, c₂.val) ∈ natGridNb m r₁.val c₁.val ↔
      (pathGraph 3 □ pathGraph m).Adj (r₁, c₁) (r₂, c₂) := by
  have := r₁.isLt; have := r₂.isLt; have := c₁.isLt; have := c₂.isLt
  simp only [natGridNb, List.mem_append, boxProd_adj, pathGraph_adj, Fin.ext_iff]
  fin_cases r₁ <;> fin_cases r₂ <;> dsimp only <;> split_ifs <;> simp <;> omega

/-- Pure-`ℕ` adjacency test on `3 × m` grid coordinates. -/
def natGridAdj (x y : ℕ × ℕ) : Bool :=
  ((x.1 + 1 == y.1 || y.1 + 1 == x.1) && x.2 == y.2) ||
    ((x.2 + 1 == y.2 || y.2 + 1 == x.2) && x.1 == y.1)

lemma natGridAdj_def (x y : ℕ × ℕ) :
    natGridAdj x y =
      (((x.1 + 1 == y.1 || y.1 + 1 == x.1) && x.2 == y.2) ||
        ((x.2 + 1 == y.2 || y.2 + 1 == x.2) && x.1 == y.1)) := rfl

lemma natGridAdj_iff {m : ℕ} {r₁ r₂ : Fin 3} {c₁ c₂ : Fin m} :
    natGridAdj (r₁.val, c₁.val) (r₂.val, c₂.val) = true ↔
      (pathGraph 3 □ pathGraph m).Adj (r₁, c₁) (r₂, c₂) := by
  simp [natGridAdj, boxProd_adj, pathGraph_adj, Fin.ext_iff]

/-- Tests whether coordinate `p = (r, c)` has bit `r` set in `l[c]`. -/
def listBit (l : List (Fin 8)) (p : ℕ × ℕ) : Bool :=
  ((l.getD p.2 0).val >>> p.1 &&& 1) == 1

lemma listBit_def (l : List (Fin 8)) (p : ℕ × ℕ) :
    listBit l p = (((l.getD p.2 0).val >>> p.1 &&& 1) == 1) := rfl

lemma listBit_ofFn_eq {m : ℕ} (f : Fin m → Fin 8) (r : Fin 3) (c : Fin m) :
    listBit (List.ofFn f) (r.val, c.val) = maskMem (f c) r := by
  have hc : (List.ofFn f).getD c.val 0 = f c := by
    simp [List.getD_eq_getElem?_getD, c.isLt]
  rw [listBit_def, hc]; rfl

lemma listBit_ofFn_colMask {m : ℕ} (S : Finset (Fin 3 × Fin m)) (r : Fin 3) (c : Fin m) :
    listBit (List.ofFn (colMask S)) (r.val, c.val) = decide ((r, c) ∈ S) := by
  rw [listBit_ofFn_eq, maskMem_colMask]

/-- Fast pure-`ℕ` bitwise check that a column-mask list `l` encodes a secure dominating set of
`pathGraph 3 □ pathGraph l.length`. -/
def fastPathSecure (l : List (Fin 8)) : Bool :=
  let m := l.length
  ([0, 1, 2] : List ℕ).all fun r ↦ (List.range m).all fun c ↦
    listBit l (r, c) || (natGridNb m r c).any fun w ↦
      listBit l w && (natGridNb m w.1 w.2).all fun z ↦
        listBit l z || (z == (r, c)) || natGridAdj z (r, c) ||
          (natGridNb m z.1 z.2).any fun u ↦ listBit l u && !(u == w)

private lemma fastPathSecure_ofFn {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m))) :
    fastPathSecure (List.ofFn (colMask S)) = true := by
  simp only [fastPathSecure, List.length_ofFn, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  intro r hr_mem c hc
  have hr : r < 3 := by rcases hr_mem with rfl | rfl | rfl <;> omega
  let rf : Fin 3 := ⟨r, hr⟩
  let cf : Fin m := ⟨c, hc⟩
  by_cases hv : (rf, cf) ∈ S
  · exact Or.inl (by
      simpa [rf, cf] using (listBit_ofFn_colMask S rf cf).trans (decide_eq_true hv))
  · obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ :=
      (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (rf, cf) hv
    have hwS' : (rw_, cw) ∈ S := Finset.mem_coe.mp hwS
    refine Or.inr ⟨(rw_.val, cw.val), mem_natGridNb_iff.mpr hadj,
      (listBit_ofFn_colMask S rw_ cw).trans (decide_eq_true hwS'), fun ⟨rz, cz⟩ hzw ↦ ?_⟩
    obtain ⟨hrz, hcz⟩ := natGridNb_bounds rw_.isLt cw.isLt hzw
    let zf : Fin 3 × Fin m := (⟨rz, hrz⟩, ⟨cz, hcz⟩)
    by_cases hzS : zf ∈ S
    · exact Or.inl (Or.inl (Or.inl
        ((listBit_ofFn_colMask S zf.1 zf.2).trans (decide_eq_true hzS))))
    · by_cases hzv : (rz, cz) = (r, c)
      · exact Or.inl (Or.inl (Or.inr (beq_iff_eq.mpr hzv)))
      · by_cases hz_adj : natGridAdj (rz, cz) (r, c) = true
        · exact Or.inl (Or.inr hz_adj)
        · have hzf_ne : zf ≠ (rf, cf) := fun h ↦
            hzv (Prod.ext (congrArg (fun p ↦ p.1.val) h) (congrArg (fun p ↦ p.2.val) h))
          have hz_not : zf ∉ ((S : Set (Fin 3 × Fin m)) \ {(rw_, cw)}) ∪ {(rf, cf)} := by
            simp [hzS, hzf_ne]
          obtain ⟨⟨ru, cu⟩, (⟨huS, huw⟩ | hueq), hzu⟩ := hdom zf hz_not
          · have huS' : (ru, cu) ∈ S := Finset.mem_coe.mp huS
            refine Or.inr ⟨(ru.val, cu.val), mem_natGridNb_iff.mpr hzu,
              (listBit_ofFn_colMask S ru cu).trans (decide_eq_true huS'), ?_⟩
            rw [Bool.not_eq_true', beq_eq_false_iff_ne]
            exact fun h ↦ huw (Prod.ext (Fin.ext (congrArg Prod.fst h))
              (Fin.ext (congrArg Prod.snd h)))
          · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, rfl⟩
            exact absurd (natGridAdj_iff.mpr hzu) hz_adj

/-- Executable Boolean check testing whether `l` satisfies column domination, has length `m` and
weight `m + 1`, and is secure on `pathGraph 3 □ pathGraph m`. -/
def checkColsList (m : ℕ) (l : List (Fin 8)) : Bool :=
  listPathDomOk l && (l.length == m) && ((l.map fastMaskCard).sum == m + 1) && fastPathSecure l

private lemma map_fastMaskCard_ofFn_sum {m : ℕ} (S : Finset (Fin 3 × Fin m)) :
    ((List.ofFn (colMask S)).map fastMaskCard).sum = S.card := by
  have hfn : (List.ofFn (colMask S)).map fastMaskCard = List.ofFn (colType S) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn
      (funext fun c ↦ (fastMaskCard_eq _).trans (colType_eq_maskCard_colMask S c).symm)
  rw [hfn, List.sum_ofFn, sum_colType_eq_card]

private lemma checkColsList_ofFn {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m)))
    (hcard : S.card = m + 1) :
    checkColsList m (List.ofFn (colMask S)) = true := by
  unfold checkColsList
  rw [listPathDomOk_ofFn hS.isDominatingSet, map_fastMaskCard_ofFn_sum, hcard,
    fastPathSecure_ofFn hS]
  simp

private lemma ofFn_colMask_split {m a : ℕ} (ha1 : 1 ≤ a) (ham : a + 1 < m)
    (S : Finset (Fin 3 × Fin m)) (ha0 : colType S ⟨a, by omega⟩ = 0) :
    List.ofFn (colMask S) =
      List.ofFn (colMask (leftSlice S a (by omega))) ++ [0] ++
        List.ofFn (colMask (rightSlice S a (by omega))) := by
  apply List.ext_getElem?
  intro i
  by_cases hlt : i < a
  · rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : i < m)),
      List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true hlt)]
    congr 1; apply finsetOfMask_inj
    rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, colFinset_leftSlice]
  · by_cases heq : i = a
    · subst heq
      rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : i < m)),
        List.append_assoc, List.getElem?_append_right (by simp),
        List.getElem?_append_left (by simp)]
      simpa using colMask_eq_zero_iff.mpr ha0
    · by_cases him : i < m
      · rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true him), List.append_assoc,
          List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega),
          List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by simp; omega))]
        congr 1; apply finsetOfMask_inj
        rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, colFinset_rightSlice]
        congr 1; ext; simp; omega
      · rw [List.getElem?_ofFn, dite_eq_right_of_eq_false (eq_false him), eq_comm,
          List.getElem?_eq_none]
        simp; omega

/-- Certified table of all size-`(m + 1)` secure column-mask vectors on `P_3 □ P_m` (`1 ≤ m ≤ 19`),
empty for `m = 0`, `m = 8`, and `m ≥ 10`. -/
def validPathCols : ℕ → List (List (Fin 8))
  | 1 => [[3], [5], [6]]
  | 2 =>
    [[0, 7], [1, 5], [1, 6], [2, 3], [2, 5], [2, 6], [3, 2], [3, 4],
      [4, 3], [4, 5], [5, 1], [5, 2], [5, 4], [6, 1], [6, 2], [7, 0]]
  | 3 =>
    [[0, 7, 2], [1, 4, 3], [1, 5, 2], [2, 1, 5], [2, 1, 6], [2, 3, 2], [2, 4, 3],
      [2, 4, 5], [2, 5, 1], [2, 5, 2], [2, 5, 4], [2, 6, 2], [2, 7, 0], [3, 4, 1],
      [3, 4, 2], [4, 1, 6], [4, 5, 2], [5, 1, 2], [5, 4, 2], [6, 1, 2], [6, 1, 4]]
  | 4 =>
    [[1, 4, 3, 2], [1, 6, 0, 5], [2, 1, 4, 3], [2, 1, 5, 2], [2, 3, 4, 1], [2, 4, 1, 6],
      [2, 4, 5, 2], [2, 5, 1, 2], [2, 5, 4, 2], [2, 6, 1, 4], [3, 4, 1, 2], [4, 1, 6, 2],
      [4, 3, 0, 5], [5, 0, 3, 4], [5, 0, 6, 1], [6, 1, 4, 2]]
  | 5 =>
    [[1, 4, 3, 4, 1], [1, 6, 0, 5, 2], [1, 6, 1, 4, 2], [2, 1, 4, 3, 2], [2, 1, 4, 3, 4],
      [2, 1, 6, 0, 5], [2, 3, 4, 1, 2], [2, 4, 1, 6, 1], [2, 4, 1, 6, 2], [2, 4, 3, 0, 5],
      [2, 5, 0, 2, 5], [2, 5, 0, 3, 4], [2, 5, 0, 6, 1], [2, 6, 1, 4, 2], [4, 1, 6, 1, 4],
      [4, 3, 0, 5, 2], [4, 3, 4, 1, 2], [5, 0, 3, 4, 2], [5, 0, 6, 1, 2], [5, 2, 0, 5, 2]]
  | 6 =>
    [[1, 4, 3, 4, 1, 2], [2, 1, 4, 3, 0, 6], [2, 1, 4, 3, 4, 1], [2, 1, 4, 3, 4, 2],
      [2, 1, 6, 0, 5, 2], [2, 1, 6, 1, 4, 2], [2, 4, 1, 6, 0, 3], [2, 4, 1, 6, 1, 2],
      [2, 4, 1, 6, 1, 4], [2, 4, 3, 0, 5, 2], [2, 4, 3, 4, 1, 2], [2, 5, 0, 2, 5, 2],
      [2, 5, 0, 3, 4, 2], [2, 5, 0, 6, 1, 2], [2, 5, 2, 0, 5, 2], [3, 0, 6, 1, 4, 2],
      [4, 1, 6, 1, 4, 2], [6, 0, 3, 4, 1, 2]]
  | 7 => [[2, 1, 4, 3, 4, 1, 2], [2, 4, 1, 6, 1, 4, 2]]
  | 9 => [[2, 1, 4, 3, 0, 6, 1, 4, 2], [2, 4, 1, 6, 0, 3, 4, 1, 2], [2, 5, 0, 2, 5, 2, 0, 5, 2]]
  | _ => []

/-- Recursively checks that every length-`m` column-mask list `revAcc.reverse ++ tail` with unique
type-`2` column `j` and all other columns of type `1` either fails `checkColsList m` or belongs to
`validPathCols m`. -/
def checkM0ZeroGo (m j : ℕ) : ℕ → List (Fin 8) → Bool
  | 0, revAcc =>
    let l := revAcc.reverse
    !(checkColsList m l) || (validPathCols m).contains l
  | d + 1, revAcc =>
    let cur := m - 1 - d
    let choices : List (Fin 8) := if cur = j then [3, 5, 6] else [1, 2, 4]
    choices.all fun x ↦ checkM0ZeroGo m j d (x :: revAcc)

private lemma checkM0ZeroGo_spec {m j : ℕ} :
    ∀ (d : ℕ) (revAcc : List (Fin 8)) (f : Fin d → Fin 8),
      (∀ i : Fin d,
        f i ∈ (if m - 1 - (d - 1 - i.val) = j then ([3, 5, 6] : List (Fin 8)) else [1, 2, 4])) →
      checkM0ZeroGo m j d revAcc = true →
      checkColsList m (revAcc.reverse ++ List.ofFn f) = true →
      revAcc.reverse ++ List.ofFn f ∈ validPathCols m
  | 0, revAcc, f, _, hgo, hchk => by
    simp only [List.ofFn_zero, List.append_nil] at hchk ⊢
    simp only [checkM0ZeroGo, hchk, Bool.not_true, Bool.false_or] at hgo
    exact List.contains_iff_mem.mp hgo
  | d + 1, revAcc, f, hf, hgo, hchk => by
    have hsplit : revAcc.reverse ++ List.ofFn f =
        (f 0 :: revAcc).reverse ++ List.ofFn (fun i : Fin d ↦ f i.succ) := by
      rw [List.ofFn_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hsplit] at hchk ⊢
    simp only [checkM0ZeroGo, List.all_eq_true] at hgo
    have h0 : f 0 ∈ (if m - 1 - d = j then ([3, 5, 6] : List (Fin 8)) else [1, 2, 4]) := by
      simpa using hf 0
    refine checkM0ZeroGo_spec d (f 0 :: revAcc) (fun i ↦ f i.succ) (fun i ↦ ?_)
      (hgo (f 0) h0) hchk
    have hsub : d + 1 - 1 - i.succ.val = d - 1 - i.val := by rw [Fin.val_succ]; omega
    have h := hf i.succ
    rwa [hsub] at h

private lemma checkM0Zero_le4_bool :
    (List.range' 1 4).all (fun m ↦
      (List.range m).all (fun j ↦ checkM0ZeroGo m j m [])) = true := by
  decide

private lemma checkM0Zero_eq5_bool :
    ([1, 2, 3] : List ℕ).all (fun j ↦ checkM0ZeroGo 5 j 5 []) = true := by
  decide

private lemma checkM0Zero_eq6_bool :
    ([2, 3] : List ℕ).all (fun j ↦ checkM0ZeroGo 6 j 6 []) = true := by
  decide

private lemma checkM0Zero_eq7_bool : checkM0ZeroGo 7 3 7 [] = true := by
  decide

private lemma m0Zero_mem_validPathCols {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7)
    {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m)))
    (hcard : S.card = m + 1) (hm0 : typeCount S 0 = 0)
    (hchk : checkColsList m (List.ofFn (colMask S)) = true) :
    List.ofFn (colMask S) ∈ validPathCols m := by
  have hbal := balance_fin3 S
  have hm3 : typeCount S 3 = 0 := by omega
  have hm2 : typeCount S 2 = 1 := by omega
  rw [typeCount_def] at hm2
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hm2
  have hj_mem : j ∈ Finset.univ.filter (fun i : Fin m ↦ colType S i = 2) := by
    rw [hj]; exact Finset.mem_singleton_self j
  have hj2 : colType S j = 2 := (Finset.mem_filter.mp hj_mem).2
  have hall1 : ∀ i : Fin m, i ≠ j → colType S i = 1 := fun i hij ↦ by
    have hne2 : colType S i ≠ 2 := fun h2 ↦ hij (Finset.mem_singleton.mp
      (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    have hne0 : colType S i ≠ 0 := fun h0 ↦ by
      have : 0 < typeCount S 0 := by
        rw [typeCount_def]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, h0⟩⟩
      omega
    have hne3 : colType S i ≠ 3 := fun h3 ↦ by
      have : 0 < typeCount S 3 := by
        rw [typeCount_def]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, h3⟩⟩
      omega
    have hle3 : colType S i ≤ 3 := by simpa using colType_le_card S i
    omega
  have hj_lt4 : 4 ≤ m → j.val < 4 := fun hm4 ↦ by
    by_contra hge
    exact not_first_four_colType_one hm4 hS
      ⟨hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hj_ge : 4 ≤ m → m - 4 ≤ j.val := fun hm4 ↦ by
    by_contra hlt
    exact not_last_four_colType_one hm4 hS
      ⟨hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
       hall1 _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hgo : checkM0ZeroGo m j.val m [] = true := by
    by_cases hm4 : m ≤ 4
    · have h1 := List.all_eq_true.mp checkM0Zero_le4_bool m
        (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
      exact List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
    · have hlo := hj_ge (by omega)
      have hhi := hj_lt4 (by omega)
      rcases (show m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl
      · exact List.all_eq_true.mp checkM0Zero_eq5_bool j.val (by simp; omega)
      · exact List.all_eq_true.mp checkM0Zero_eq6_bool j.val (by simp; omega)
      · have hj3 : j.val = 3 := by omega
        rw [hj3]; exact checkM0Zero_eq7_bool
  simpa using checkM0ZeroGo_spec m [] (colMask S) (fun i ↦ by
    have hidx : m - 1 - (m - 1 - i.val) = i.val := by have := i.isLt; omega
    rw [hidx]
    by_cases hij : i.val = j.val
    · simp only [hij, ite_true]
      have h2 : colMask S i ∈ ({3, 5, 6} : Finset (Fin 8)) :=
        colMask_mem_type2_iff.mpr ((Fin.ext hij : i = j) ▸ hj2)
      have hconv : ∀ x : Fin 8, x ∈ ({3, 5, 6} : Finset (Fin 8)) →
          x ∈ ([3, 5, 6] : List (Fin 8)) := by decide
      exact hconv _ h2
    · simp only [hij, ite_false]
      have h1 : colMask S i ∈ ({1, 2, 4} : Finset (Fin 8)) :=
        colMask_mem_type1_iff.mpr (hall1 i (fun h ↦ hij (congrArg Fin.val h)))
      have hconv : ∀ x : Fin 8, x ∈ ({1, 2, 4} : Finset (Fin 8)) →
          x ∈ ([1, 2, 4] : List (Fin 8)) := by decide
      exact hconv _ h1) hgo (by simpa using hchk)

private lemma checkEndZero2_bool :
    (List.finRange 8).all (fun x ↦
      (!(checkColsList 2 [0, x]) || (validPathCols 2).contains [0, x]) &&
      (!(checkColsList 2 [x, 0]) || (validPathCols 2).contains [x, 0])) = true := by
  decide

private lemma checkEndZero3_bool :
    (List.finRange 8).all (fun x ↦ (List.finRange 8).all (fun y ↦
      (!(checkColsList 3 [0, x, y]) || (validPathCols 3).contains [0, x, y]) &&
      (!(checkColsList 3 [x, y, 0]) || (validPathCols 3).contains [x, y, 0]))) = true := by
  decide

private def checkSplitsAt (m : ℕ) : Bool :=
  (List.range m).all fun a ↦
    !(decide (1 ≤ a) && decide (a + 1 < m)) ||
      (validPathCols a).all fun l ↦ (validPathCols (m - 1 - a)).all fun r ↦
        !(checkColsList m (l ++ [0] ++ r)) ||
          (validPathCols m).contains (l ++ [0] ++ r)

private lemma checkSplits_le6 : (List.range' 1 6).all checkSplitsAt = true := by decide
private lemma checkSplits_7 : checkSplitsAt 7 = true := by decide
private lemma checkSplits_8 : checkSplitsAt 8 = true := by decide
private lemma checkSplits_9 : checkSplitsAt 9 = true := by decide
private lemma checkSplits_10 : checkSplitsAt 10 = true := by decide
private lemma checkSplits_11 : checkSplitsAt 11 = true := by decide
private lemma checkSplits_ge12 : (List.range' 12 8).all checkSplitsAt = true := by decide

private lemma split_mem_validPathCols {m a : ℕ} (hm1 : 1 ≤ m) (hm19 : m ≤ 19)
    (ha1 : 1 ≤ a) (ha2 : a + 1 < m) {l r : List (Fin 8)}
    (hl : l ∈ validPathCols a) (hr : r ∈ validPathCols (m - 1 - a))
    (hchk : checkColsList m (l ++ [0] ++ r) = true) :
    l ++ [0] ++ r ∈ validPathCols m := by
  have h1 : checkSplitsAt m = true := by
    by_cases hm6 : m ≤ 6
    · exact List.all_eq_true.mp checkSplits_le6 m (List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩)
    · by_cases hm12 : 12 ≤ m
      · exact List.all_eq_true.mp checkSplits_ge12 m
          (List.mem_range'.mpr ⟨m - 12, by omega, by omega⟩)
      · rcases (show m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact checkSplits_7
        · exact checkSplits_8
        · exact checkSplits_9
        · exact checkSplits_10
        · exact checkSplits_11
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr (by omega))
  have hcond : (decide (1 ≤ a) && decide (a + 1 < m)) = true := by simp [ha1, ha2]
  simp only [hcond, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 l hl) r hr
  simp only [hchk, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

/-- Completeness of `validPathCols` across all `1 ≤ m ≤ 19`: every size-`(m + 1)` secure dominating
set of `pathGraph 3 □ pathGraph m` has `List.ofFn (colMask S) ∈ validPathCols m`. -/
theorem mem_validPathCols_of_card_eq_succ {m : ℕ} (hm1 : 1 ≤ m) (hm19 : m ≤ 19)
    {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m)))
    (hcard : S.card = m + 1) :
    List.ofFn (colMask S) ∈ validPathCols m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hchk := checkColsList_ofFn hS hcard
    by_cases hm0 : typeCount S 0 = 0
    · have hm7 : m ≤ 7 := by
        by_contra hgt
        have := typeCount_zero_pos_of_card_eq_succ (by omega) hS hcard
        omega
      exact m0Zero_mem_validPathCols hm1 hm7 hS hcard hm0 hchk
    · by_cases hint : ∃ c : Fin m, 1 ≤ c.val ∧ c.val + 1 < m ∧ colType S c = 0
      · obtain ⟨c, hc1, hc2, hc0⟩ := hint
        have hcards := card_slices_of_card_eq_succ hc1 hc2 hS hcard hc0
        have hL := ih c.val c.isLt hc1 (by omega) (isSecureDominatingSet_leftSlice c.isLt hS hc0)
          hcards.1
        have hR := ih (m - 1 - c.val) (by omega) (by omega) (by omega)
          (isSecureDominatingSet_rightSlice c.isLt hS hc0) hcards.2
        rw [ofFn_colMask_split hc1 hc2 S hc0] at hchk ⊢
        exact split_mem_validPathCols hm1 hm19 hc1 hc2 hL hR hchk
      · push Not at hint
        have hm_le3 : m ≤ 3 := by
          by_contra hgt
          rw [typeCount_def] at hm0
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm0)
          have hc0 : colType S c = 0 := (Finset.mem_filter.mp hc).2
          by_cases hc_zero : c.val = 0
          · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc_zero
            exact not_colType_zero_eq_zero_of_four_le (by omega) hS hcard (hc_eq ▸ hc0)
          · by_cases hc_last : c.val = m - 1
            · have hc_eq : c = ⟨m - 1, by omega⟩ := Fin.ext hc_last
              exact not_colType_last_eq_zero_of_four_le (by omega) hS hcard (hc_eq ▸ hc0)
            · exact hint c (by omega) (by have := c.isLt; omega) hc0
        have hm_ge2 : 2 ≤ m := by
          by_contra hlt; obtain rfl : m = 1 := by omega
          rw [typeCount_def] at hm0
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm0)
          have hc0 : colType S c = 0 := (Finset.mem_filter.mp hc).2
          have hc_eq : c = 0 := Fin.ext (by omega)
          rw [hc_eq] at hc0
          have : S.card = colType S 0 := by rw [← sum_colType_eq_card, Fin.sum_univ_one]
          omega
        rw [typeCount_def] at hm0
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm0)
        have hc0 : colType S c = 0 := (Finset.mem_filter.mp hc).2
        rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
        · have hfn : List.ofFn (colMask S) = [colMask S 0, colMask S 1] := by simp [List.ofFn_succ]
          fin_cases c
          · change colType S 0 = 0 at hc0
            rw [hfn, colMask_eq_zero_iff.mpr hc0] at hchk ⊢
            have hx := (Bool.and_eq_true _ _).mp
              (List.all_eq_true.mp checkEndZero2_bool (colMask S 1) (List.mem_finRange _)) |>.1
            simp only [hchk, Bool.not_true, Bool.false_or] at hx
            exact List.contains_iff_mem.mp hx
          · change colType S 1 = 0 at hc0
            rw [hfn, colMask_eq_zero_iff.mpr hc0] at hchk ⊢
            have hx := (Bool.and_eq_true _ _).mp
              (List.all_eq_true.mp checkEndZero2_bool (colMask S 0) (List.mem_finRange _)) |>.2
            simp only [hchk, Bool.not_true, Bool.false_or] at hx
            exact List.contains_iff_mem.mp hx
        · have hfn : List.ofFn (colMask S) = [colMask S 0, colMask S 1, colMask S 2] := by
            simp [List.ofFn_succ]
          fin_cases c
          · change colType S 0 = 0 at hc0
            rw [hfn, colMask_eq_zero_iff.mpr hc0] at hchk ⊢
            have hxy := (Bool.and_eq_true _ _).mp
              (List.all_eq_true.mp (List.all_eq_true.mp checkEndZero3_bool
                (colMask S 1) (List.mem_finRange _)) (colMask S 2) (List.mem_finRange _)) |>.1
            simp only [hchk, Bool.not_true, Bool.false_or] at hxy
            exact List.contains_iff_mem.mp hxy
          · exact absurd hc0 (hint 1 le_rfl (by omega))
          · change colType S 2 = 0 at hc0
            rw [hfn, colMask_eq_zero_iff.mpr hc0] at hchk ⊢
            have hxy := (Bool.and_eq_true _ _).mp
              (List.all_eq_true.mp (List.all_eq_true.mp checkEndZero3_bool
                (colMask S 0) (List.mem_finRange _)) (colMask S 1) (List.mem_finRange _)) |>.2
            simp only [hchk, Bool.not_true, Bool.false_or] at hxy
            exact List.contains_iff_mem.mp hxy

private lemma getElem?_ofFn_eq {m : ℕ} (f : Fin m → Fin 8) (i : Fin m) :
    (List.ofFn f)[i.val]? = some (f i) := by
  simp [i.isLt]

/-- Every size-`(m + 1)` secure dominating set of `pathGraph 3 □ pathGraph m` for `m ∈ {7, 9}` has
both end columns equal to `{1}` (the middle vertex). -/
theorem colFinset_ends_of_card_eq_succ_seven_or_nine {m : ℕ} (hm : m = 7 ∨ m = 9)
    {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m)))
    (hcard : S.card = m + 1) :
    colFinset S ⟨0, by omega⟩ = {1} ∧ colFinset S ⟨m - 1, by omega⟩ = {1} := by
  have hmem := mem_validPathCols_of_card_eq_succ (by omega) (by omega) hS hcard
  rcases hm with rfl | rfl
  · change List.ofFn (colMask S) ∈ [[2, 1, 4, 3, 4, 1, 2], [2, 4, 1, 6, 1, 4, 2]] at hmem
    have h0_last : colMask S 0 = 2 ∧ colMask S 6 = 2 := by
      rcases List.mem_cons.mp hmem with h | h
      · exact ⟨Option.some.inj ((getElem?_ofFn_eq (colMask S) 0).symm.trans
            (by rw [h]; rfl)),
          Option.some.inj ((getElem?_ofFn_eq (colMask S) 6).symm.trans
            (by rw [h]; rfl))⟩
      · rcases List.mem_cons.mp h with h | h
        · exact ⟨Option.some.inj ((getElem?_ofFn_eq (colMask S) 0).symm.trans
              (by rw [h]; rfl)),
            Option.some.inj ((getElem?_ofFn_eq (colMask S) 6).symm.trans
              (by rw [h]; rfl))⟩
        · cases h
    exact ⟨(colMask_eq_iff_colFinset.mp h0_last.1).trans (by decide),
      (colMask_eq_iff_colFinset.mp h0_last.2).trans (by decide)⟩
  · change List.ofFn (colMask S) ∈
      [[2, 1, 4, 3, 0, 6, 1, 4, 2], [2, 4, 1, 6, 0, 3, 4, 1, 2],
        [2, 5, 0, 2, 5, 2, 0, 5, 2]] at hmem
    have h0_last : colMask S 0 = 2 ∧ colMask S 8 = 2 := by
      rcases List.mem_cons.mp hmem with h | h
      · exact ⟨Option.some.inj ((getElem?_ofFn_eq (colMask S) 0).symm.trans
            (by rw [h]; rfl)),
          Option.some.inj ((getElem?_ofFn_eq (colMask S) 8).symm.trans
            (by rw [h]; rfl))⟩
      · rcases List.mem_cons.mp h with h | h
        · exact ⟨Option.some.inj ((getElem?_ofFn_eq (colMask S) 0).symm.trans
              (by rw [h]; rfl)),
            Option.some.inj ((getElem?_ofFn_eq (colMask S) 8).symm.trans
              (by rw [h]; rfl))⟩
        · rcases List.mem_cons.mp h with h | h
          · exact ⟨Option.some.inj ((getElem?_ofFn_eq (colMask S) 0).symm.trans
                (by rw [h]; rfl)),
              Option.some.inj ((getElem?_ofFn_eq (colMask S) 8).symm.trans
                (by rw [h]; rfl))⟩
          · cases h
    exact ⟨(colMask_eq_iff_colFinset.mp h0_last.1).trans (by decide),
      (colMask_eq_iff_colFinset.mp h0_last.2).trans (by decide)⟩

end CertifiedSmallLists

/-! ### 2. Exact Formula for $\gamma_s(P_3 \mathbin{\square} P_n)$ Across All $n \ge 2$ -/

section ExactFormula

private lemma not_card_eq_succ_of_validPathCols_empty {m : ℕ} (hm1 : 1 ≤ m) (hm19 : m ≤ 19)
    (hemp : validPathCols m = []) :
    m + 2 ≤ secureDominationNumber (pathGraph 3 □ pathGraph m) := by
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 3 □ pathGraph m)
  rw [← hcard]
  have hge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph hm1
  rw [← hcard] at hge
  by_contra hlt
  have hmem := mem_validPathCols_of_card_eq_succ hm1 hm19 hS (by omega)
  rw [hemp] at hmem; cases hmem

/-- Exact secure domination number at $n = 8$: $\gamma_s(P_3 \mathbin{\square} P_8) = 10$
(witnessing the `n = 8, 9, 10` index shift in `\label{thm-P3Pn}`). -/
theorem secureDominationNumber_pathGraph_three_boxProd_pathGraph_eight :
    secureDominationNumber (pathGraph 3 □ pathGraph 8) = 10 :=
  le_antisymm (secureDominationNumber_pathGraph_three_boxProd_pathGraph_le (by omega))
    (not_card_eq_succ_of_validPathCols_empty (by omega) (by omega) rfl)

/-- Exact secure domination number at $n = 9$: $\gamma_s(P_3 \mathbin{\square} P_9) = 10$
(witnessing the `n = 8, 9, 10` index shift in `\label{thm-P3Pn}`). -/
theorem secureDominationNumber_pathGraph_three_boxProd_pathGraph_nine :
    secureDominationNumber (pathGraph 3 □ pathGraph 9) = 10 :=
  le_antisymm (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inr rfl))
    (succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph (by omega))

/-- Exact secure domination number at $n = 10$: $\gamma_s(P_3 \mathbin{\square} P_{10}) = 12$
(witnessing the `n = 8, 9, 10` index shift in `\label{thm-P3Pn}`). -/
theorem secureDominationNumber_pathGraph_three_boxProd_pathGraph_ten :
    secureDominationNumber (pathGraph 3 □ pathGraph 10) = 12 :=
  le_antisymm (secureDominationNumber_pathGraph_three_boxProd_pathGraph_le (by omega))
    (not_card_eq_succ_of_validPathCols_empty (by omega) (by omega) rfl)

private lemma colType_zero_ge_two_of_colType_one_eq_zero {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph n) (S : Set (Fin 3 × Fin n)))
    (hcard : S.card = n + 1) (hc1 : colType S ⟨1, by omega⟩ = 0) :
    2 ≤ colType S ⟨0, by omega⟩ := by
  by_contra hlt2
  have hne0 := not_colType_zero_eq_zero_of_four_le hn hS hcard
  have h0_eq1 : colType S ⟨0, by omega⟩ = 1 := by omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h0_eq1
  fin_cases r
  · exact not_colFinset_pred_singleton_zero (a := 1) le_rfl (by omega) hS hcard hc1 hr
  · have hpre := checkPrefixCols_of_isSecure (m := 3) (by omega) hS
    rw [show (fun i : Fin 3 ↦ colMask S ⟨i.val, by omega⟩) =
      ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩] by
      ext i; fin_cases i <;> rfl] at hpre
    have hm0' : colMask S ⟨0, by omega⟩ = 2 := colMask_eq_iff_colFinset.mpr (by rw [hr]; decide)
    have hm1' : colMask S ⟨1, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hc1
    rw [hm0', hm1'] at hpre
    have hfalse : ∀ m₂ : Fin 8, checkPrefixCols ![2, 0, m₂] = false := by decide
    exact Bool.noConfusion (hpre.symm.trans (hfalse _))
  · exact not_colFinset_pred_singleton_two (a := 1) le_rfl (by omega) hS hcard hc1 hr

private lemma not_colType_one_eq_zero_of_rem {n : ℕ} (hn : 4 ≤ n)
    (hrem : secureDominationNumber (pathGraph 3 □ pathGraph (n - 2)) = n)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph n) (S : Set (Fin 3 × Fin n)))
    (hcard : S.card = n + 1) (hc1 : colType S ⟨1, by omega⟩ = 0) : False := by
  have hcol0 := colType_zero_ge_two_of_colType_one_eq_zero hn hS hcard hc1
  have htrim := path_trim_prefix (l := 2) (by omega) (by omega) hS hc1
  rw [Fin.sum_univ_two, hrem, hcard] at htrim
  dsimp only [Fin.val_zero, Fin.val_one] at htrim
  omega

/-- Exact secure domination number of $P_3 \mathbin{\square} P_n$ for all `2 ≤ n`:
$n + 1$ for $2 \le n \le 7$ or $n = 9$, and $n + 2$ for $n = 8$ or $n \ge 10$. -/
theorem secureDominationNumber_pathGraph_three_boxProd_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    secureDominationNumber (pathGraph 3 □ pathGraph n) =
      if n ≤ 7 ∨ n = 9 then n + 1 else n + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    split_ifs with hsmall
    · exact le_antisymm (secureDominationNumber_p3_le_succ_of_small hn hsmall)
        (succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph (by omega))
    · refine le_antisymm (secureDominationNumber_pathGraph_three_boxProd_pathGraph_le hn) ?_
      by_cases hn8 : n = 8
      · subst hn8; exact secureDominationNumber_pathGraph_three_boxProd_pathGraph_eight.ge
      · by_cases hn19 : n ≤ 19
        · refine not_card_eq_succ_of_validPathCols_empty (by omega) hn19 ?_
          rcases (show n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨
              n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · obtain ⟨S, hS, hcard_eq⟩ :=
            exists_isSecureDominatingSet_card_eq (pathGraph 3 □ pathGraph n)
          rw [← hcard_eq]
          have hge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph
            (n := n) (by omega)
          rw [← hcard_eq] at hge
          by_contra hlt
          have hcard : S.card = n + 1 := by omega
          have hm0 := typeCount_zero_pos_of_card_eq_succ (by omega) hS hcard
          rw [typeCount_def] at hm0
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hm0
          have hc0 : colType S c = 0 := (Finset.mem_filter.mp hc).2
          have hc_ne0 : c.val ≠ 0 := fun h ↦ by
            have hc_eq : c = ⟨0, by omega⟩ := Fin.ext h
            exact not_colType_zero_eq_zero_of_four_le (by omega) hS hcard (hc_eq ▸ hc0)
          have hc_ne_last : c.val ≠ n - 1 := fun h ↦ by
            have hc_eq : c = ⟨n - 1, by omega⟩ := Fin.ext h
            exact not_colType_last_eq_zero_of_four_le (by omega) hS hcard (hc_eq ▸ hc0)
          have hrem_n2 : secureDominationNumber (pathGraph 3 □ pathGraph (n - 2)) = n := by
            have h := ih (n - 2) (by omega) (by omega)
            simp only [show ¬ (n - 2 ≤ 7 ∨ n - 2 = 9) by omega, ite_false] at h
            omega
          by_cases hc1 : c.val = 1
          · have hc_eq : c = ⟨1, by omega⟩ := Fin.ext hc1
            exact not_colType_one_eq_zero_of_rem (by omega) hrem_n2 hS hcard (hc_eq ▸ hc0)
          · by_cases hc_pen : c.val = n - 2
            · refine not_colType_one_eq_zero_of_rem (by omega) hrem_n2
                (isSecure_map_gridColRev hS) (by rw [Finset.card_map]; exact hcard) ?_
              rw [colType_map_gridColRev, show (⟨1, by omega⟩ : Fin n).rev = c by
                ext; simp only [Fin.val_rev]; omega]
              exact hc0
            · have := c.isLt
              have hsplit := path_split_empty_col c.isLt hS hc0
              have hL := ih c.val c.isLt (by omega)
              have hR := ih (n - 1 - c.val) (by omega) (by omega)
              by_cases hLbig : c.val ≤ 7 ∨ c.val = 9
              · have hRnot : ¬ (n - 1 - c.val ≤ 7 ∨ n - 1 - c.val = 9) := by omega
                simp only [hLbig, hRnot, ite_true, ite_false] at hL hR; omega
              · simp only [hLbig, ite_false] at hL
                have hRge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph
                  (n := n - 1 - c.val) (by omega)
                omega

end ExactFormula

end Papers.arxiv_2103_01406
