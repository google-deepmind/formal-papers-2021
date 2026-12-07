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

public import Papers.arxiv_2103_01406.P3PathExact

/-!
# Type-`1` Periodicity and Pattern Theorems on $P_3 \mathbin{\square} C_n$

Executable column-mask infrastructure on cylindrical grids $P_3 \mathbin{\square} C_n$, local
window-security extraction, period-`3` forcing on six consecutive distinct type-`1` copies
(`\label{thm-111111}`), three-distinct-rows corollaries (`\label{cor-P3Cnthreedifferent}`), and the
divisibility corollary $3 \mid k$ when every copy has type `1` (`\label{cor-P3Cn0mod3}`), formalized
in Lean with standard Lean axioms.

## Main declarations

- **Cylindrical grid symmetries and mask checkers**: `cylRowFlip`, `cylColRot`, `cylColRev`,
  `cylNeighbors`, `cylAdjBool`, `checkCycleCols`, `fastCycleSecure`, `checkWindowInterior`,
  `fastWindowInterior`, `finsetOfCycleCols`.
- **`111111` periodicity (`\label{thm-111111}`) and `P_3 □ C_7` counterexample**:
  `colFinset_add_three_eq_of_six_type_one`,
  `colFinset_add_three_eq_of_six_type_one_card_eq_succ`,
  `exists_pattern_111111_colFinset_ne_fin7`.
- **Distinct-row corollaries (`\label{cor-P3Cnthreedifferent}`) and counterexample**:
  `pairwise_colFinset_ne_of_six_type_one`,
  `pairwise_colFinset_ne_of_six_type_one_card_eq_succ`,
  `exists_pattern_1111_colFinset_eq_fin7`.
- **All-type-`1` divisibility (`\label{cor-P3Cn0mod3}`)**:
  `mod_three_eq_zero_of_forall_colType_one`.
- **Forbidden `111111111` pattern (`\label{lem-P3Cn1s}`)**:
  `not_pattern_nine_type_one`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): `\label{thm-111111}`, `\label{fig-9cases}`,
  `\label{cor-P3Cnthreedifferent}`, `\label{cor-P3Cn0mod3}`, `\label{lem-P3Cn1s}`,
  `\label{fig-P3Cndiagonal}` (`sdresultsels.tex`, lines 461–579).

## Formalization notes

- **`\label{thm-111111}` (adjacent distinctness hypothesis)**: The proof of Theorem
  `\label{thm-111111}` (`arXiv:2103.01406v2`, line 464) explicitly enumerates only configurations
  where *"no neighbouring copies share the same vertex in $S$"*, omitting that hypothesis from the
  theorem statement. Without adjacent distinctness, `finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` on
  $P_3 \mathbin{\square} C_7$ (`|S| = 8`) contains six consecutive type-`1` copies (`[4, 1, 2, 2, 1,
  4]` at columns `6, 0, 1, 2, 3, 4`) whose first and fourth copies (`{2}` and `{1}`) differ
  (`exists_pattern_111111_colFinset_ne_fin7`). With adjacent distinctness, period `3` holds for all
  $n \ge 3$ (`colFinset_add_three_eq_of_six_type_one`).
- **`\label{cor-P3Cnthreedifferent}` (`k = 7` counterexample and `1111` vs `111111`)**: At $k = 7$
  ($7 \equiv 1 \pmod{3}$), `finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` has $|S| = 8 = k + 1$ and
  contains `1111` at columns `0, 1, 2, 3` with `colFinset S 1 = colFinset S 2 = {1}`
  (`exists_pattern_1111_colFinset_eq_fin7`), because $\gamma_s(P_3 \mathbin{\square} P_7) = 8 =
  k + 1$ allows cutting between equal adjacent copies. Moreover, Theorem `\label{thm-111111}`
  requires six consecutive type-`1` copies (`pairwise_colFinset_ne_of_six_type_one` and
  `pairwise_colFinset_ne_of_six_type_one_card_eq_succ`); once $\gamma_s(P_3 \mathbin{\square} C_k)$
  is established in `P3Cycle.lean`, `1111` under $|S| = k + 1$ also holds for $k = 4$ and all
  $k \ge 10$ with $k \equiv 1 \pmod{3}$
  (`pairwise_colFinset_ne_of_four_type_one_of_card_eq_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Cylindrical Symmetries and Executable Boolean Checkers -/

section CylindricalGrid

/-- Row-reversal automorphism of `pathGraph 3 □ cycleGraph n`. -/
def cylRowFlip (n : ℕ) :
    pathGraph 3 □ cycleGraph n ≃g pathGraph 3 □ cycleGraph n :=
  boxProdCongr rowRevIso (Iso.refl : cycleGraph n ≃g cycleGraph n)

/-- Cyclic column-rotation automorphism of `pathGraph 3 □ cycleGraph n` shifting by `s`. -/
def cylColRot (n s : ℕ) :
    pathGraph 3 □ cycleGraph n ≃g pathGraph 3 □ cycleGraph n :=
  boxProdCongr (Iso.refl : pathGraph 3 ≃g pathGraph 3) (cycleRotIso n s).symm

/-- Column-reversal automorphism of `pathGraph 3 □ cycleGraph n`. -/
def cylColRev (n : ℕ) :
    pathGraph 3 □ cycleGraph n ≃g pathGraph 3 □ cycleGraph n :=
  boxProdCongr (Iso.refl : pathGraph 3 ≃g pathGraph 3) (cycleRevIso n)

lemma isSecure_map_cylRowFlip {n : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    IsSecureDominatingSet (pathGraph 3 □ cycleGraph n)
      ((S.map (cylRowFlip n).toEquiv.toEmbedding : Finset _) : Set (Fin 3 × Fin n)) := by
  simpa [Finset.coe_map] using
    (Iso.isSecureDominatingSet_image_iff (cylRowFlip n) (S : Set (Fin 3 × Fin n))).mpr hS

lemma isSecure_map_cylColRot {n s : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    IsSecureDominatingSet (pathGraph 3 □ cycleGraph n)
      ((S.map (cylColRot n s).toEquiv.toEmbedding : Finset _) : Set (Fin 3 × Fin n)) := by
  simpa [Finset.coe_map] using
    (Iso.isSecureDominatingSet_image_iff (cylColRot n s) (S : Set (Fin 3 × Fin n))).mpr hS

lemma isSecure_map_cylColRev {n : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    IsSecureDominatingSet (pathGraph 3 □ cycleGraph n)
      ((S.map (cylColRev n).toEquiv.toEmbedding : Finset _) : Set (Fin 3 × Fin n)) := by
  simpa [Finset.coe_map] using
    (Iso.isSecureDominatingSet_image_iff (cylColRev n) (S : Set (Fin 3 × Fin n))).mpr hS

lemma mem_map_cylRowFlip {n : ℕ} (S : Finset (Fin 3 × Fin n)) (r : Fin 3) (c : Fin n) :
    (r, c) ∈ S.map (cylRowFlip n).toEquiv.toEmbedding ↔ (r.rev, c) ∈ S := by
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨⟨r', c'⟩, hS, heq⟩ ↦ ?_, fun hS ↦ ⟨(r.rev, c), hS, ?_⟩⟩
  · have hr : r'.rev = r := congrArg Prod.fst heq
    have hc : c' = c := congrArg Prod.snd heq
    subst hc; rw [← hr, Fin.rev_rev]; exact hS
  · change (r.rev.rev, c) = (r, c); rw [Fin.rev_rev]

lemma colFinset_map_cylRowFlip {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colFinset (S.map (cylRowFlip n).toEquiv.toEmbedding) c =
      (colFinset S c).map Fin.revPerm.toEmbedding := by
  ext r; rw [mem_colFinset, mem_map_cylRowFlip]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, mem_colFinset]
  exact ⟨fun h ↦ ⟨r.rev, h, Fin.rev_rev r⟩, fun ⟨x, hx, heq⟩ ↦ by subst heq; rwa [Fin.rev_rev]⟩

lemma colType_map_cylRowFlip {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colType (S.map (cylRowFlip n).toEquiv.toEmbedding) c = colType S c := by
  rw [colType_def, colType_def, colFinset_map_cylRowFlip, Finset.card_map]

lemma colFinset_map_cylColRot {n : ℕ} (hn : 0 < n) (s : ℕ)
    (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colFinset (S.map (cylColRot n s).toEquiv.toEmbedding) j =
      colFinset S ⟨(s + j.val) % n, Nat.mod_lt _ hn⟩ := by
  ext r; simp only [mem_colFinset, Finset.mem_map, RelIso.coe_fn_toEquiv,
    Function.Embedding.coeFn_mk]
  have hsymm : (cylColRot n s).symm (r, j) = (r, ⟨(s + j.val) % n, Nat.mod_lt _ hn⟩) := by
    ext <;> [rfl; (change (cycleRotIso n s j).val = _; rw [cycleRotIso_val hn s j, add_comm])]
  refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_, fun h ↦ ⟨(cylColRot n s).symm (r, j), by rwa [hsymm], by simp⟩⟩
  have hx' : x = (cylColRot n s).symm (r, j) := (cylColRot n s).toEquiv.eq_symm_apply.mpr hx
  rwa [← hsymm, ← hx']

lemma colType_map_cylColRot {n : ℕ} (hn : 0 < n) (s : ℕ)
    (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colType (S.map (cylColRot n s).toEquiv.toEmbedding) j =
      colType S ⟨(s + j.val) % n, Nat.mod_lt _ hn⟩ := by
  rw [colType_def, colType_def, colFinset_map_cylColRot hn s S j]

lemma typeCount_map_cylColRot {n : ℕ} (hn : 0 < n) (s : ℕ)
    (S : Finset (Fin 3 × Fin n)) (t : ℕ) :
    typeCount (S.map (cylColRot n s).toEquiv.toEmbedding) t = typeCount S t := by
  rw [typeCount_def, typeCount_def]
  refine Finset.card_bij (fun j _ ↦ cycleRotIso n s j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun a _ b _ h ↦ (cycleRotIso n s).injective h)
    (fun i hi ↦ ⟨(cycleRotIso n s).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by simp⟩)
  · have h := (Finset.mem_filter.mp hj).2
    rw [colType_map_cylColRot hn s S j] at h
    convert h using 2; ext; rw [cycleRotIso_val hn s j, add_comm]
  · rw [colType_map_cylColRot hn s S]
    have h := (Finset.mem_filter.mp hi).2
    convert h using 2
    have hval : (cycleRotIso n s ((cycleRotIso n s).symm i)).val = i.val := by simp
    ext; dsimp only; rw [← hval, cycleRotIso_val hn s, add_comm]

lemma colFinset_map_cylColRev {n : ℕ} (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colFinset (S.map (cylColRev n).toEquiv.toEmbedding) j = colFinset S j.rev := by
  ext r; simp only [mem_colFinset, Finset.mem_map, RelIso.coe_fn_toEquiv,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨⟨r', c'⟩, hxS, hx⟩ ↦ ?_, fun h ↦ ⟨(r, j.rev), h, ?_⟩⟩
  · have hr : r' = r := congrArg Prod.fst hx
    have hc : c'.rev = j := congrArg Prod.snd hx
    subst hr; rw [← hc, Fin.rev_rev]; exact hxS
  · change (r, j.rev.rev) = (r, j); rw [Fin.rev_rev]

lemma colType_map_cylColRev {n : ℕ} (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colType (S.map (cylColRev n).toEquiv.toEmbedding) j = colType S j.rev := by
  rw [colType_def, colType_def, colFinset_map_cylColRev]

/-- Subset of `Fin 3 × Fin n` specified by a column-mask profile `cols : Fin n → Fin 8` (identical
as a `Finset` to `finsetOfCols`, named for clarity in cycle contexts). -/
abbrev finsetOfCycleCols {n : ℕ} (cols : Fin n → Fin 8) : Finset (Fin 3 × Fin n) :=
  finsetOfCols cols

/-- Neighbor list of `c : Fin n` in `cycleGraph n`. -/
def cycleColNeighbors {n : ℕ} (c : Fin n) : List (Fin n) :=
  if h : n ≤ 1 then []
  else if n = 2 then [⟨1 - c.val, by have := c.isLt; omega⟩]
  else [⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩,
    ⟨(c.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩]

private lemma cycleGraph_adj_iff_mod {n : ℕ} (hn : 3 ≤ n) {c₁ c₂ : Fin n} :
    (cycleGraph n).Adj c₁ c₂ ↔
      c₂.val = (c₁.val + 1) % n ∨ c₂.val = (c₁.val + (n - 1)) % n := by
  have := c₁.isLt; have := c₂.isLt
  match n with
  | m + 2 =>
    rw [cycleGraph_adj', fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
    constructor
    · rintro ((h | ⟨hc1, h⟩) | (h | ⟨h, hc2⟩))
      · exact Or.inr (by rw [show c₁.val + (m + 2 - 1) = c₂.val + 1 * (m + 2) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      · exact Or.inr (by rw [hc1, zero_add, Nat.mod_eq_of_lt (by omega : m + 2 - 1 < m + 2), h])
      · exact Or.inl (by rw [← h, Nat.mod_eq_of_lt (by omega)])
      · exact Or.inl (by rw [show c₁.val + 1 = m + 2 by omega, Nat.mod_self]; exact h)
    · rintro (h | h)
      · by_cases hlt : c₁.val + 1 < m + 2
        · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inr (Or.inl h.symm)
        · rw [show c₁.val + 1 = m + 2 by omega, Nat.mod_self] at h
          exact Or.inr (Or.inr ⟨h, by omega⟩)
      · by_cases h0 : c₁.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at h
          exact Or.inl (Or.inr ⟨h0, by omega⟩)
        · rw [show c₁.val + (m + 2 - 1) = (c₁.val - 1) + 1 * (m + 2) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h
          exact Or.inl (Or.inl (by omega))

lemma mem_cycleColNeighbors_iff {n : ℕ} {c₁ c₂ : Fin n} :
    c₂ ∈ cycleColNeighbors c₁ ↔ (cycleGraph n).Adj c₁ c₂ := by
  have := c₁.isLt; have := c₂.isLt
  unfold cycleColNeighbors
  by_cases hn1 : n ≤ 1
  · simp only [hn1, dite_true, List.not_mem_nil, false_iff]
    match n with
    | 0 => exact c₁.elim0
    | 1 => simp [cycleGraph]
  · simp only [hn1, dite_false]
    by_cases hn2 : n = 2
    · subst hn2
      simp only [ite_true, List.mem_singleton, Fin.ext_iff]
      fin_cases c₁ <;> fin_cases c₂ <;> decide
    · simp only [hn2, ite_false, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
      exact (cycleGraph_adj_iff_mod (by omega)).symm

/-- Neighbor list of `v : Fin 3 × Fin n` in `pathGraph 3 □ cycleGraph n`. -/
def cylNeighbors {n : ℕ} (v : Fin 3 × Fin n) : List (Fin 3 × Fin n) :=
  (rowNeighbors v.1).map (·, v.2) ++ (cycleColNeighbors v.2).map (v.1, ·)

lemma mem_cylNeighbors_iff {n : ℕ} {v w : Fin 3 × Fin n} :
    w ∈ cylNeighbors v ↔ (pathGraph 3 □ cycleGraph n).Adj v w := by
  rcases v with ⟨rv, cv⟩; rcases w with ⟨rw_, cw⟩
  simp only [cylNeighbors, List.mem_append, List.mem_map, Prod.mk.injEq, boxProd_adj]
  constructor
  · rintro (⟨r, hr, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩)
    · exact Or.inl ⟨mem_rowNeighbors_iff.mp hr, rfl⟩
    · exact Or.inr ⟨mem_cycleColNeighbors_iff.mp hc, rfl⟩
  · rintro (⟨hr, rfl⟩ | ⟨hc, rfl⟩)
    · exact Or.inl ⟨rw_, mem_rowNeighbors_iff.mpr hr, rfl, rfl⟩
    · exact Or.inr ⟨cw, mem_cycleColNeighbors_iff.mpr hc, rfl, rfl⟩

/-- Executable Boolean adjacency test on `pathGraph 3 □ cycleGraph n`. -/
def cylAdjBool {n : ℕ} (x y : Fin 3 × Fin n) : Bool :=
  decide (y ∈ cylNeighbors x)

lemma cylAdjBool_eq_true_iff {n : ℕ} {x y : Fin 3 × Fin n} :
    cylAdjBool x y = true ↔ (pathGraph 3 □ cycleGraph n).Adj x y := by
  simp [cylAdjBool, mem_cylNeighbors_iff]

/-- Executable Boolean check deciding whether `finsetOfCols cols` is a secure dominating set of
`pathGraph 3 □ cycleGraph n`. -/
def checkCycleCols {n : ℕ} (cols : Fin n → Fin 8) : Bool :=
  (List.finRange 3).all fun r ↦ (List.finRange n).all fun c ↦
    let v := (r, c)
    maskMem (cols c) r || (cylNeighbors v).any fun w ↦
      maskMem (cols w.2) w.1 && (cylNeighbors w).all fun z ↦
        maskMem (cols z.2) z.1 || decide (z = v) || cylAdjBool z v ||
          (cylNeighbors z).any fun u ↦ maskMem (cols u.2) u.1 && decide (u ≠ w)

lemma isSecureDominatingSet_finsetOfCycleCols {n : ℕ} {cols : Fin n → Fin 8}
    (h : checkCycleCols cols = true) :
    IsSecureDominatingSet (pathGraph 3 □ cycleGraph n)
      ((finsetOfCols cols : Finset (Fin 3 × Fin n)) : Set (Fin 3 × Fin n)) := by
  refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
  simp only [Finset.mem_coe, mem_finsetOfCols] at hv
  simp only [checkCycleCols, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h r trivial c trivial with hvS | ⟨w, hw_nb, hwS, hz_all⟩
  · exact absurd hvS hv
  · refine ⟨w, (mem_finsetOfCols cols w).mpr hwS, mem_cylNeighbors_iff.mp hw_nb,
      fun z hzS hzv hzw ↦ ?_⟩
    simp only [Finset.mem_coe, mem_finsetOfCols] at hzS
    have hzw' : z ∈ cylNeighbors w := mem_cylNeighbors_iff.mpr hzw.symm
    rcases hz_all z hzw' with ((hz1 | hz2) | hz3) | ⟨u, hu_nb, huS, huw⟩
    · exact absurd hz1 hzS
    · exact absurd hz2 hzv
    · exact Or.inl (cylAdjBool_eq_true_iff.mp hz3)
    · exact Or.inr ⟨u, (mem_finsetOfCols cols u).mpr huS, huw, mem_cylNeighbors_iff.mp hu_nb⟩

lemma checkCycleCols_of_isSecure {n : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    checkCycleCols (colMask S) = true := by
  simp only [checkCycleCols, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  intro r _ c _
  by_cases hv : (r, c) ∈ S
  · exact Or.inl (by rw [maskMem_colMask]; exact decide_eq_true hv)
  · obtain ⟨w, hwS, hadj, hdom⟩ := (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, c) hv
    refine Or.inr ⟨w, mem_cylNeighbors_iff.mpr hadj,
      by rw [maskMem_colMask]; exact decide_eq_true hwS, fun z hzw ↦ ?_⟩
    by_cases hzS : z ∈ S
    · exact Or.inl (Or.inl (Or.inl (by rw [maskMem_colMask]; exact decide_eq_true hzS)))
    · by_cases hzv : z = (r, c)
      · exact Or.inl (Or.inl (Or.inr hzv))
      · by_cases hz_adj : cylAdjBool z (r, c) = true
        · exact Or.inl (Or.inr hz_adj)
        · have hz_not : z ∉ ((S : Set (Fin 3 × Fin n)) \ {w}) ∪ {(r, c)} := by simp [hzS, hzv]
          obtain ⟨u, (⟨huS, huw⟩ | rfl), hzu⟩ := hdom z hz_not
          · exact Or.inr ⟨u, mem_cylNeighbors_iff.mpr hzu,
              by rw [maskMem_colMask]; exact decide_eq_true huS, huw⟩
          · exact absurd (cylAdjBool_eq_true_iff.mpr hzu) hz_adj

/-- Executable Boolean check verifying local secure domination at interior columns `c` satisfying
`2 ≤ c.val` and `c.val + 2 < m` inside an `m`-column window `cols : Fin m → Fin 8` (allowing
boundary columns `0` and `m - 1` conservatively to be covered from outside the window). -/
def checkWindowInterior {m : ℕ} (cols : Fin m → Fin 8) : Bool :=
  (List.finRange 3).all fun r ↦ (List.finRange m).all fun c ↦
    decide (c.val < 2) || decide (m ≤ c.val + 2) || maskMem (cols c) r ||
      (gridNeighbors (r, c)).any fun w ↦
        maskMem (cols w.2) w.1 && (gridNeighbors w).all fun z ↦
          decide (z.2.val = 0) || decide (m ≤ z.2.val + 1) ||
            maskMem (cols z.2) z.1 || decide (z = (r, c)) || gridAdjBool z (r, c) ||
            (gridNeighbors z).any fun u ↦ maskMem (cols u.2) u.1 && decide (u ≠ w)

private lemma cyl_adj_iff_val {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3} {c₁ c₂ : Fin n} :
    (pathGraph 3 □ cycleGraph n).Adj (r₁, c₁) (r₂, c₂) ↔
      ((r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) ∧ c₁.val = c₂.val) ∨
      ((c₂.val = (c₁.val + 1) % n ∨ c₂.val = (c₁.val + (n - 1)) % n) ∧ r₁.val = r₂.val) := by
  simp [boxProd_adj, pathGraph_adj, cycleGraph_adj_iff_mod hn, Fin.ext_iff]

private lemma grid_adj_iff_val {m : ℕ} {r₁ r₂ : Fin 3} {c₁ c₂ : Fin m} :
    (pathGraph 3 □ pathGraph m).Adj (r₁, c₁) (r₂, c₂) ↔
      ((r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) ∧ c₁.val = c₂.val) ∨
      ((c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) ∧ r₁.val = r₂.val) := by
  simp [boxProd_adj, pathGraph_adj, Fin.ext_iff]

private lemma cyl_adj_to_window {n m : ℕ} (hn : 3 ≤ n) (hmn : m ≤ n)
    {r₁ r₂ : Fin 3} {c₁ : Fin m} {c₂ : Fin n}
    (hlo : 1 ≤ c₁.val) (hhi : c₁.val + 1 < m)
    (hadj : (pathGraph 3 □ cycleGraph n).Adj (r₁, ⟨c₁.val, by omega⟩) (r₂, c₂)) :
    ∃ hc₂ : c₂.val < m, (pathGraph 3 □ pathGraph m).Adj (r₁, c₁) (r₂, ⟨c₂.val, hc₂⟩) := by
  have := c₁.isLt; have := c₂.isLt
  rw [cyl_adj_iff_val hn] at hadj
  rcases hadj with ⟨hr, hc⟩ | ⟨hc | hc, hr⟩
  · dsimp only at hc
    exact ⟨by omega, grid_adj_iff_val.mpr (Or.inl ⟨hr, hc⟩)⟩
  · dsimp only at hc
    rw [Nat.mod_eq_of_lt (by omega : c₁.val + 1 < n)] at hc
    exact ⟨by omega, grid_adj_iff_val.mpr (Or.inr ⟨Or.inl hc.symm, hr⟩)⟩
  · dsimp only at hc
    rw [show c₁.val + (n - 1) = (c₁.val - 1) + 1 * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc
    exact ⟨by omega, grid_adj_iff_val.mpr (Or.inr ⟨Or.inr (by dsimp; omega), hr⟩)⟩

/-- Any `m`-column cyclic window `(s + i) % n` (`m ≤ n`, `3 ≤ n`) of a secure dominating set `S`
on `pathGraph 3 □ cycleGraph n` satisfies `checkWindowInterior`. -/
lemma checkWindowInterior_of_isSecure {n m : ℕ} (hn : 3 ≤ n) (hmn : m ≤ n) (s : ℕ)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    checkWindowInterior
      (fun i : Fin m ↦ colMask S ⟨(s + i.val) % n, Nat.mod_lt _ (by omega)⟩) = true := by
  let S' := S.map (cylColRot n s).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := s) hS
  have hmask : ∀ i : Fin m,
      colMask S ⟨(s + i.val) % n, Nat.mod_lt _ (by omega)⟩ = colMask S' ⟨i.val, by omega⟩ := by
    intro i; apply finsetOfMask_inj
    rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask,
      colFinset_map_cylColRot (by omega) s S]
  simp only [hmask]
  simp only [checkWindowInterior, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  intro r _ c _
  have := c.isLt
  by_cases hc_lo : c.val < 2
  · exact Or.inl (Or.inl (Or.inl hc_lo))
  · by_cases hc_hi : m ≤ c.val + 2
    · exact Or.inl (Or.inl (Or.inr hc_hi))
    · by_cases hv : (r, ⟨c.val, by omega⟩) ∈ S'
      · exact Or.inl (Or.inr (by rw [maskMem_colMask]; exact decide_eq_true hv))
      · obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ :=
          (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r, ⟨c.val, by omega⟩) hv
        obtain ⟨hcw_lt, hadj_w⟩ := cyl_adj_to_window hn hmn (by omega) (by omega) hadj
        let w : Fin 3 × Fin m := (rw_, ⟨cw.val, hcw_lt⟩)
        refine Or.inr ⟨w, mem_gridNeighbors_iff.mpr hadj_w,
          by dsimp [w]; rw [maskMem_colMask]; exact decide_eq_true hwS,
          fun ⟨rz, cz⟩ hzw ↦ ?_⟩
        have := cz.isLt
        by_cases hz0 : cz.val = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz0))))
        · by_cases hzm : m ≤ cz.val + 1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzm))))
          · by_cases hzS : (rz, ⟨cz.val, by omega⟩) ∈ S'
            · exact Or.inl (Or.inl (Or.inl (Or.inr
                (by dsimp; rw [maskMem_colMask]; exact decide_eq_true hzS))))
            · by_cases hzv : (rz, cz) = (r, c)
              · exact Or.inl (Or.inl (Or.inr hzv))
              · by_cases hz_adj : gridAdjBool (rz, cz) (r, c) = true
                · exact Or.inl (Or.inr hz_adj)
                · have hz_not : (rz, ⟨cz.val, by omega⟩) ∉
                      ((S' : Set (Fin 3 × Fin n)) \ {(rw_, cw)}) ∪ {(r, ⟨c.val, by omega⟩)} := by
                    rintro (⟨h1, _⟩ | h2)
                    · exact hzS h1
                    · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp h2) with ⟨rfl, hcz⟩
                      rw [Fin.ext_iff] at hcz; exact hzv (Prod.ext rfl (Fin.ext hcz))
                  obtain ⟨⟨ru, cu⟩, (⟨huS, huw⟩ | hueq), hzu⟩ := hdom _ hz_not
                  · obtain ⟨hcu_lt, hadj_u⟩ :=
                      cyl_adj_to_window hn hmn (c₁ := cz) (by omega) (by omega) hzu
                    refine Or.inr ⟨(ru, ⟨cu.val, hcu_lt⟩), mem_gridNeighbors_iff.mpr hadj_u,
                      by dsimp; rw [maskMem_colMask]; exact decide_eq_true huS, fun h ↦ ?_⟩
                    rcases Prod.mk.injEq .. |>.mp h with ⟨rfl, hcu_eq⟩
                    rw [Fin.ext_iff] at hcu_eq; exact huw (Prod.ext rfl (Fin.ext hcu_eq))
                  · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, hcu⟩
                    rw [Fin.ext_iff] at hcu
                    obtain ⟨hcu_lt, hadj_u⟩ :=
                      cyl_adj_to_window hn hmn (c₁ := cz) (by omega) (by omega) hzu
                    have hadj_vc : (pathGraph 3 □ pathGraph m).Adj (rz, cz) (ru, c) := by
                      convert hadj_u using 2; ext; exact hcu.symm
                    exact absurd (gridAdjBool_eq_true_iff.mpr hadj_vc) hz_adj

/-- Pure-`ℕ` neighbor list of `(r, c)` in `pathGraph 3 □ cycleGraph n` (`3 ≤ n`). -/
def natCycleNb (n r c : ℕ) : List (ℕ × ℕ) :=
  (match r with | 0 => [(1, c)] | 1 => [(0, c), (2, c)] | _ => [(1, c)]) ++
    [(r, (c + 1) % n), (r, (c + (n - 1)) % n)]

private lemma natCycleNb_bounds {n r c : ℕ} (hn : 3 ≤ n) (hr : r < 3) (hc : c < n) {p : ℕ × ℕ}
    (hp : p ∈ natCycleNb n r c) : p.1 < 3 ∧ p.2 < n := by
  rcases p with ⟨r', c'⟩
  simp only [natCycleNb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | (hp | hp)
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp at hp <;> omega
  · rcases Prod.mk.injEq .. |>.mp hp with ⟨rfl, rfl⟩
    exact ⟨hr, Nat.mod_lt _ (by omega)⟩
  · rcases Prod.mk.injEq .. |>.mp hp with ⟨rfl, rfl⟩
    exact ⟨hr, Nat.mod_lt _ (by omega)⟩

private lemma mem_natCycleNb_iff {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3} {c₁ c₂ : Fin n} :
    (r₂.val, c₂.val) ∈ natCycleNb n r₁.val c₁.val ↔
      (pathGraph 3 □ cycleGraph n).Adj (r₁, c₁) (r₂, c₂) := by
  rw [cyl_adj_iff_val hn]
  simp only [natCycleNb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  fin_cases r₁ <;> fin_cases r₂ <;> simp [eq_comm]

/-- Pure-`ℕ` adjacency test on `pathGraph 3 □ cycleGraph n` (`3 ≤ n`). -/
def natCycleAdj (n : ℕ) (x y : ℕ × ℕ) : Bool :=
  ((x.1 + 1 == y.1 || y.1 + 1 == x.1) && x.2 == y.2) ||
    ((y.2 == (x.2 + 1) % n || y.2 == (x.2 + (n - 1)) % n) && x.1 == y.1)

private lemma natCycleAdj_iff {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3} {c₁ c₂ : Fin n} :
    natCycleAdj n (r₁.val, c₁.val) (r₂.val, c₂.val) = true ↔
      (pathGraph 3 □ cycleGraph n).Adj (r₁, c₁) (r₂, c₂) := by
  rw [cyl_adj_iff_val hn]
  simp [natCycleAdj]

/-- Fast pure-`ℕ` bitwise check that a column-mask list `l` of length `n ≥ 3` encodes a secure
dominating set of `pathGraph 3 □ cycleGraph n`. -/
def fastCycleSecure (l : List (Fin 8)) : Bool :=
  let n := l.length
  ([0, 1, 2] : List ℕ).all fun r ↦ (List.range n).all fun c ↦
    listBit l (r, c) || (natCycleNb n r c).any fun w ↦
      listBit l w && (natCycleNb n w.1 w.2).all fun z ↦
        listBit l z || (z == (r, c)) || natCycleAdj n z (r, c) ||
          (natCycleNb n z.1 z.2).any fun u ↦ listBit l u && !(u == w)

lemma fastCycleSecure_ofFn {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    fastCycleSecure (List.ofFn (colMask S)) = true := by
  simp only [fastCycleSecure, List.length_ofFn, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  intro r hr_mem c hc
  have hr : r < 3 := by rcases hr_mem with rfl | rfl | rfl <;> omega
  let rf : Fin 3 := ⟨r, hr⟩
  let cf : Fin n := ⟨c, hc⟩
  have hbit : ∀ (x : Fin 3) (y : Fin n),
      listBit (List.ofFn (colMask S)) (x.val, y.val) = decide ((x, y) ∈ S) :=
    listBit_ofFn_colMask S
  by_cases hv : (rf, cf) ∈ S
  · exact Or.inl ((hbit rf cf).trans (decide_eq_true hv))
  · obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ :=
      (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (rf, cf) hv
    have hwS' : (rw_, cw) ∈ S := Finset.mem_coe.mp hwS
    refine Or.inr ⟨(rw_.val, cw.val), (mem_natCycleNb_iff hn).mpr hadj,
      (hbit rw_ cw).trans (decide_eq_true hwS'), fun ⟨rz, cz⟩ hzw ↦ ?_⟩
    obtain ⟨hrz, hcz⟩ := natCycleNb_bounds hn rw_.isLt cw.isLt hzw
    let zf : Fin 3 × Fin n := (⟨rz, hrz⟩, ⟨cz, hcz⟩)
    by_cases hzS : zf ∈ S
    · exact Or.inl (Or.inl (Or.inl ((hbit zf.1 zf.2).trans (decide_eq_true hzS))))
    · by_cases hzv : (rz, cz) = (r, c)
      · exact Or.inl (Or.inl (Or.inr (beq_iff_eq.mpr hzv)))
      · by_cases hz_adj : natCycleAdj n (rz, cz) (r, c) = true
        · exact Or.inl (Or.inr hz_adj)
        · have hzf_ne : zf ≠ (rf, cf) := fun h ↦
            hzv (Prod.ext (congrArg (fun p ↦ p.1.val) h) (congrArg (fun p ↦ p.2.val) h))
          have hz_not : zf ∉ ((S : Set (Fin 3 × Fin n)) \ {(rw_, cw)}) ∪ {(rf, cf)} := by
            simp [hzS, hzf_ne]
          obtain ⟨⟨ru, cu⟩, (⟨huS, huw⟩ | hueq), hzu⟩ := hdom zf hz_not
          · have huS' : (ru, cu) ∈ S := Finset.mem_coe.mp huS
            refine Or.inr ⟨(ru.val, cu.val), (mem_natCycleNb_iff hn).mpr hzu,
              (hbit ru cu).trans (decide_eq_true huS'), ?_⟩
            rw [Bool.not_eq_true', beq_eq_false_iff_ne]
            exact fun h ↦ huw (Prod.ext (Fin.ext (congrArg Prod.fst h))
              (Fin.ext (congrArg Prod.snd h)))
          · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, rfl⟩
            exact absurd ((natCycleAdj_iff hn).mpr hzu) hz_adj

/-- Fast pure-`ℕ` check verifying local secure domination at interior columns `2 ≤ c` and
`c + 2 < l.length` inside a cyclic window `l`. -/
def fastWindowInterior (l : List (Fin 8)) : Bool :=
  let m := l.length
  ([0, 1, 2] : List ℕ).all fun r ↦ (List.range m).all fun c ↦
    decide (c < 2) || decide (m ≤ c + 2) || listBit l (r, c) ||
      (natGridNb m r c).any fun w ↦
        listBit l w && (natGridNb m w.1 w.2).all fun z ↦
          decide (z.2 = 0) || decide (m ≤ z.2 + 1) ||
            listBit l z || (z == (r, c)) || natGridAdj z (r, c) ||
            (natGridNb m z.1 z.2).any fun u ↦ listBit l u && !(u == w)

lemma fastWindowInterior_of_isSecure {n m : ℕ} (hn : 3 ≤ n) (hmn : m ≤ n) (s : ℕ)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n))) :
    fastWindowInterior
      (List.ofFn fun i : Fin m ↦ colMask S ⟨(s + i.val) % n, Nat.mod_lt _ (by omega)⟩) = true := by
  let S' := S.map (cylColRot n s).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := s) hS
  have hfn : (fun i : Fin m ↦ colMask S ⟨(s + i.val) % n, Nat.mod_lt _ (by omega)⟩) =
      (fun i : Fin m ↦ colMask S' ⟨i.val, by omega⟩) := by
    funext i; apply finsetOfMask_inj
    rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask,
      colFinset_map_cylColRot (by omega) s S]
  rw [hfn]
  have hbit : ∀ (x : Fin 3) (y : Fin m),
      listBit (List.ofFn fun i : Fin m ↦ colMask S' ⟨i.val, by omega⟩) (x.val, y.val) =
        decide ((x, ⟨y.val, by omega⟩) ∈ S') := fun x y ↦ by
    rw [listBit_ofFn_eq, maskMem_colMask]
  simp only [fastWindowInterior, List.length_ofFn, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true]
  intro r hr_mem c hc
  have hr : r < 3 := by rcases hr_mem with rfl | rfl | rfl <;> omega
  let rf : Fin 3 := ⟨r, hr⟩
  let cf : Fin m := ⟨c, hc⟩
  by_cases hc_lo : c < 2
  · exact Or.inl (Or.inl (Or.inl hc_lo))
  · by_cases hc_hi : m ≤ c + 2
    · exact Or.inl (Or.inl (Or.inr hc_hi))
    · by_cases hv : (rf, ⟨c, by omega⟩) ∈ S'
      · exact Or.inl (Or.inr ((hbit rf cf).trans (decide_eq_true hv)))
      · obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ :=
          (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (rf, ⟨c, by omega⟩) hv
        have hwS' : (rw_, cw) ∈ S' := Finset.mem_coe.mp hwS
        obtain ⟨hcw_lt, hadj_w⟩ :=
          cyl_adj_to_window hn hmn (c₁ := cf) (by dsimp [cf]; omega) (by dsimp [cf]; omega) hadj
        let cwf : Fin m := ⟨cw.val, hcw_lt⟩
        refine Or.inr ⟨(rw_.val, cwf.val), mem_natGridNb_iff.mpr hadj_w,
          (hbit rw_ cwf).trans (decide_eq_true hwS'), fun ⟨rz, cz⟩ hzw ↦ ?_⟩
        obtain ⟨hrz, hcz⟩ := natGridNb_bounds rw_.isLt hcw_lt hzw
        let rzf : Fin 3 := ⟨rz, hrz⟩
        let czf : Fin m := ⟨cz, hcz⟩
        by_cases hz0 : cz = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz0))))
        · by_cases hzm : m ≤ cz + 1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hzm))))
          · by_cases hzS : (rzf, ⟨cz, by omega⟩) ∈ S'
            · exact Or.inl (Or.inl (Or.inl (Or.inr
                ((hbit rzf czf).trans (decide_eq_true hzS)))))
            · by_cases hzv : (rz, cz) = (r, c)
              · exact Or.inl (Or.inl (Or.inr (beq_iff_eq.mpr hzv)))
              · by_cases hz_adj : natGridAdj (rz, cz) (r, c) = true
                · exact Or.inl (Or.inr hz_adj)
                · have hz_not : (rzf, ⟨cz, by omega⟩) ∉
                      ((S' : Set (Fin 3 × Fin n)) \ {(rw_, cw)}) ∪ {(rf, ⟨c, by omega⟩)} := by
                    rintro (⟨h1, _⟩ | h2)
                    · exact hzS h1
                    · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp h2) with ⟨hr', hc'⟩
                      exact hzv (Prod.ext (congrArg Fin.val hr') (congrArg Fin.val hc'))
                  obtain ⟨⟨ru, cu⟩, (⟨huS, huw⟩ | hueq), hzu⟩ := hdom _ hz_not
                  · have huS' : (ru, cu) ∈ S' := Finset.mem_coe.mp huS
                    obtain ⟨hcu_lt, hadj_u⟩ :=
                      cyl_adj_to_window hn hmn (c₁ := czf) (by dsimp [czf]; omega)
                        (by dsimp [czf]; omega) hzu
                    let cuf : Fin m := ⟨cu.val, hcu_lt⟩
                    refine Or.inr ⟨(ru.val, cuf.val), mem_natGridNb_iff.mpr hadj_u,
                      (hbit ru cuf).trans (decide_eq_true huS'), ?_⟩
                    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
                    exact fun h ↦ huw (Prod.ext (Fin.ext (congrArg Prod.fst h))
                      (Fin.ext (congrArg Prod.snd h)))
                  · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, hcu⟩
                    rw [Fin.ext_iff] at hcu; dsimp only at hcu
                    obtain ⟨hcu_lt, hadj_u⟩ :=
                      cyl_adj_to_window hn hmn (c₁ := czf) (by dsimp [czf]; omega)
                        (by dsimp [czf]; omega) hzu
                    have hadj_vc : (pathGraph 3 □ pathGraph m).Adj (rzf, czf) (rf, cf) := by
                      rwa [show cf = ⟨cu.val, hcu_lt⟩ from Fin.ext hcu.symm]
                    exact absurd (natGridAdj_iff.mpr hadj_vc) hz_adj

end CylindricalGrid

/-! ### 2. `111111` Periodicity (`\label{thm-111111}`) and Corollaries -/

section PeriodicityAndCorollaries

lemma mem_t1_list {x : Fin 8} (hx : x ∈ ({1, 2, 4} : Finset (Fin 8))) :
    x ∈ ([1, 2, 4] : List (Fin 8)) := by
  revert x hx; decide

lemma mem_t2_list {x : Fin 8} (hx : x ∈ ({3, 5, 6} : Finset (Fin 8))) :
    x ∈ ([3, 5, 6] : List (Fin 8)) := by
  revert x hx; decide

private def checkSixWindowPair (m₁ m₂ : Fin 8) : Bool :=
  ([1, 2, 4] : List (Fin 8)).all fun m₃ ↦ (m₂ == m₃) ||
    ([1, 2, 4] : List (Fin 8)).all fun m₄ ↦ (m₃ == m₄) || (m₁ == m₄) ||
      ([1, 2, 4] : List (Fin 8)).all fun m₅ ↦ (m₄ == m₅) ||
        ([1, 2, 4] : List (Fin 8)).all fun m₆ ↦ (m₅ == m₆) ||
          (List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
            !(fastWindowInterior [x, m₁, m₂, m₃, m₄, m₅, m₆, y])

private lemma checkSixWindowPair_12 : checkSixWindowPair 1 2 = true := by decide
private lemma checkSixWindowPair_14 : checkSixWindowPair 1 4 = true := by decide
private lemma checkSixWindowPair_21 : checkSixWindowPair 2 1 = true := by decide
private lemma checkSixWindowPair_24 : checkSixWindowPair 2 4 = true := by decide
private lemma checkSixWindowPair_41 : checkSixWindowPair 4 1 = true := by decide
private lemma checkSixWindowPair_42 : checkSixWindowPair 4 2 = true := by decide

private lemma six_window_period_of_mem {m₁ m₂ m₃ m₄ m₅ m₆ : Fin 8}
    (h1 : m₁ ∈ ([1, 2, 4] : List (Fin 8))) (h2 : m₂ ∈ ([1, 2, 4] : List (Fin 8)))
    (h3 : m₃ ∈ ([1, 2, 4] : List (Fin 8))) (h4 : m₄ ∈ ([1, 2, 4] : List (Fin 8)))
    (h5 : m₅ ∈ ([1, 2, 4] : List (Fin 8))) (h6 : m₆ ∈ ([1, 2, 4] : List (Fin 8)))
    (h12 : m₁ ≠ m₂) (h23 : m₂ ≠ m₃) (h34 : m₃ ≠ m₄) (h45 : m₄ ≠ m₅) (h56 : m₅ ≠ m₆) :
    m₁ = m₄ ∨ ∀ x y : Fin 8, fastWindowInterior [x, m₁, m₂, m₃, m₄, m₅, m₆, y] = false := by
  have hpair : checkSixWindowPair m₁ m₂ = true := by
    rcases List.mem_cons.mp h1 with rfl | h1
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact absurd rfl h12
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact checkSixWindowPair_12
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact checkSixWindowPair_14
          · cases h2
    · rcases List.mem_cons.mp h1 with rfl | h1
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact checkSixWindowPair_21
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact absurd rfl h12
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact checkSixWindowPair_24
            · cases h2
      · rcases List.mem_cons.mp h1 with rfl | h1
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact checkSixWindowPair_41
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact checkSixWindowPair_42
            · rcases List.mem_cons.mp h2 with rfl | h2
              · exact absurd rfl h12
              · cases h2
        · cases h1
  have h3' := List.all_eq_true.mp hpair m₃ h3
  simp only [beq_eq_false_iff_ne.mpr h23, Bool.false_or] at h3'
  have h4' := List.all_eq_true.mp h3' m₄ h4
  simp only [beq_eq_false_iff_ne.mpr h34, Bool.false_or] at h4'
  rcases Bool.or_eq_true _ _ |>.mp h4' with h14 | h5''
  · exact Or.inl (beq_iff_eq.mp h14)
  · have h5' := List.all_eq_true.mp h5'' m₅ h5
    simp only [beq_eq_false_iff_ne.mpr h45, Bool.false_or] at h5'
    have h6' := List.all_eq_true.mp h5' m₆ h6
    simp only [beq_eq_false_iff_ne.mpr h56, Bool.false_or] at h6'
    refine Or.inr fun x y ↦ ?_
    have hxy := List.all_eq_true.mp (List.all_eq_true.mp h6' x (List.mem_finRange _)) y
      (List.mem_finRange _)
    simpa [Bool.not_eq_true'] using hxy

private lemma not_all_type_one_fin4_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₀ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₁ ↦
      ([1, 2, 4] : List (Fin 8)).all (fun m₂ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₃ ↦
        !(fastCycleSecure [m₀, m₁, m₂, m₃]))))) = true := by
  decide

private lemma not_all_type_one_fin5_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₀ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₁ ↦
      ([1, 2, 4] : List (Fin 8)).all (fun m₂ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₃ ↦
        ([1, 2, 4] : List (Fin 8)).all (fun m₄ ↦
          !(fastCycleSecure [m₀, m₁, m₂, m₃, m₄])))))) = true := by
  decide

private lemma not_all_type_one_fin4_of_six {S : Finset (Fin 3 × Fin 4)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 4) (S : Set (Fin 3 × Fin 4)))
    (s : ℕ) (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % 4, by omega⟩ = 1) : False := by
  have hall : ∀ i : Fin 4, colMask S i ∈ ([1, 2, 4] : List (Fin 8)) := fun i ↦ by
    refine mem_t1_list (colMask_mem_type1_iff.mpr ?_)
    have hd : (s + ((i.val + 4 - s % 4) % 4)) % 4 = i.val := by have := i.isLt; omega
    convert ht ⟨(i.val + 4 - s % 4) % 4, by omega⟩ using 2
    exact Fin.ext hd.symm
  have hsec := fastCycleSecure_ofFn (by omega) hS
  rw [show List.ofFn (colMask S) = [colMask S 0, colMask S 1, colMask S 2, colMask S 3] by
    simp [List.ofFn_succ]] at hsec
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp not_all_type_one_fin4_bool _ (hall 0)) _ (hall 1)) _ (hall 2)) _ (hall 3)
  simp [hsec] at hf

private lemma not_all_type_one_fin5_of_six {S : Finset (Fin 3 × Fin 5)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 5) (S : Set (Fin 3 × Fin 5)))
    (s : ℕ) (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % 5, by omega⟩ = 1) : False := by
  have hall : ∀ i : Fin 5, colMask S i ∈ ([1, 2, 4] : List (Fin 8)) := fun i ↦ by
    refine mem_t1_list (colMask_mem_type1_iff.mpr ?_)
    have hd : (s + ((i.val + 5 - s % 5) % 5)) % 5 = i.val := by have := i.isLt; omega
    convert ht ⟨(i.val + 5 - s % 5) % 5, by omega⟩ using 2
    exact Fin.ext hd.symm
  have hsec := fastCycleSecure_ofFn (by omega) hS
  rw [show List.ofFn (colMask S) =
    [colMask S 0, colMask S 1, colMask S 2, colMask S 3, colMask S 4] by
    simp [List.ofFn_succ]] at hsec
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp not_all_type_one_fin5_bool _ (hall 0)) _ (hall 1)) _ (hall 2))
    _ (hall 3)) _ (hall 4)
  simp [hsec] at hf

private lemma six_period_fin6_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₀ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₁ ↦
      ([1, 2, 4] : List (Fin 8)).all (fun m₂ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₃ ↦
        ([1, 2, 4] : List (Fin 8)).all (fun m₄ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₅ ↦
          (m₀ == m₁) || (m₁ == m₂) || (m₂ == m₃) || (m₃ == m₄) || (m₄ == m₅) || (m₀ == m₃) ||
            !(fastCycleSecure [m₀, m₁, m₂, m₃, m₄, m₅]))))))) = true := by
  decide

private lemma six_period_fin7_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₀ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₁ ↦
      ([1, 2, 4] : List (Fin 8)).all (fun m₂ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₃ ↦
        ([1, 2, 4] : List (Fin 8)).all (fun m₄ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₅ ↦
          (m₀ == m₁) || (m₁ == m₂) || (m₂ == m₃) || (m₃ == m₄) || (m₄ == m₅) || (m₀ == m₃) ||
            (List.finRange 8).all (fun m₆ ↦
              !(fastCycleSecure [m₀, m₁, m₂, m₃, m₄, m₅, m₆])))))))) = true := by
  decide

/-- Theorem `\label{thm-111111}` (sharp form with the proof's adjacent-distinctness hypothesis):
if six consecutive copies `s, s + 1, ..., s + 5` (modulo `n`, `3 ≤ n`) of $P_3$ in
$P_3 \mathbin{\square} C_n$ each have type `1` and no two consecutive copies among them share the
same vertex in `S`, then the first and fourth copies (`s` and `s + 3` modulo `n`) coincide. -/
theorem colFinset_add_three_eq_of_six_type_one {n : ℕ} (hn : 3 ≤ n) (s : ℕ)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n)))
    (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % n, Nat.mod_lt _ (by omega)⟩ = 1)
    (hdist : ∀ j : Fin 5,
      colFinset S ⟨(s + j.val) % n, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :
    colFinset S ⟨s % n, Nat.mod_lt _ (by omega)⟩ =
      colFinset S ⟨(s + 3) % n, Nat.mod_lt _ (by omega)⟩ := by
  by_cases hn3 : n = 3
  · subst hn3; congr 1; ext; dsimp only; omega
  · by_cases hn4 : n = 4
    · subst hn4; exact False.elim (not_all_type_one_fin4_of_six hS s ht)
    · by_cases hn5 : n = 5
      · subst hn5; exact False.elim (not_all_type_one_fin5_of_six hS s ht)
      · let S' := S.map (cylColRot n s).toEquiv.toEmbedding
        have hS' := isSecure_map_cylColRot (s := s) hS
        have hcf : ∀ j : ℕ, (hj : j < n) →
            colFinset S' ⟨j, hj⟩ = colFinset S ⟨(s + j) % n, Nat.mod_lt _ (by omega)⟩ :=
          fun j hj ↦ colFinset_map_cylColRot (by omega) s S ⟨j, hj⟩
        have hm1 : ∀ (j : ℕ) (hj : j < 6),
            colMask S' ⟨j, by omega⟩ ∈ ([1, 2, 4] : List (Fin 8)) := fun j hj ↦
          mem_t1_list (colMask_mem_type1_iff.mpr
            (by rw [colType_map_cylColRot (by omega)]; exact ht ⟨j, hj⟩))
        have hne : ∀ (j : ℕ) (hj : j < 5),
            colMask S' ⟨j, by omega⟩ ≠ colMask S' ⟨j + 1, by omega⟩ := fun j hj h ↦ by
          apply hdist ⟨j, hj⟩
          have := congrArg finsetOfMask h
          rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, hcf, hcf] at this
          simpa [Nat.add_assoc] using this
        suffices colMask S' ⟨0, by omega⟩ = colMask S' ⟨3, by omega⟩ by
          have h := congrArg finsetOfMask this
          rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, hcf, hcf] at h
          simpa using h
        by_cases hn6 : n = 6
        · subst hn6
          have hsec := fastCycleSecure_ofFn (by omega) hS'
          have hlist : List.ofFn (colMask S') =
              [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
                colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩] := by
            simp [List.ofFn_succ]
          rw [hlist] at hsec
          have hb := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
            (List.all_eq_true.mp (List.all_eq_true.mp
              (List.all_eq_true.mp six_period_fin6_bool _ (hm1 0 (by omega)))
              _ (hm1 1 (by omega))) _ (hm1 2 (by omega)))
            _ (hm1 3 (by omega))) _ (hm1 4 (by omega))) _ (hm1 5 (by omega))
          have h01 := beq_eq_false_iff_ne.mpr (hne 0 (by omega))
          have h12 := beq_eq_false_iff_ne.mpr (hne 1 (by omega))
          have h23 := beq_eq_false_iff_ne.mpr (hne 2 (by omega))
          have h34 := beq_eq_false_iff_ne.mpr (hne 3 (by omega))
          have h45 := beq_eq_false_iff_ne.mpr (hne 4 (by omega))
          simp only [h01, h12, h23, h34, h45, hsec, Bool.false_or, Bool.not_true,
            Bool.or_false] at hb
          exact beq_iff_eq.mp hb
        · by_cases hn7 : n = 7
          · subst hn7
            have hsec := fastCycleSecure_ofFn (by omega) hS'
            have hlist : List.ofFn (colMask S') =
                [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
                  colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
                  colMask S' ⟨6, by omega⟩] := by
              simp [List.ofFn_succ]
            rw [hlist] at hsec
            have hb := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
              (List.all_eq_true.mp (List.all_eq_true.mp
                (List.all_eq_true.mp six_period_fin7_bool _ (hm1 0 (by omega)))
                _ (hm1 1 (by omega))) _ (hm1 2 (by omega)))
              _ (hm1 3 (by omega))) _ (hm1 4 (by omega))) _ (hm1 5 (by omega))
            have h01 := beq_eq_false_iff_ne.mpr (hne 0 (by omega))
            have h12 := beq_eq_false_iff_ne.mpr (hne 1 (by omega))
            have h23 := beq_eq_false_iff_ne.mpr (hne 2 (by omega))
            have h34 := beq_eq_false_iff_ne.mpr (hne 3 (by omega))
            have h45 := beq_eq_false_iff_ne.mpr (hne 4 (by omega))
            simp only [h01, h12, h23, h34, h45, Bool.false_or] at hb
            rcases Bool.or_eq_true _ _ |>.mp hb with heq | hall
            · exact beq_iff_eq.mp heq
            · have hf := List.all_eq_true.mp hall (colMask S' ⟨6, by omega⟩) (List.mem_finRange _)
              rw [hsec] at hf; exact Bool.noConfusion hf
          · have hn8 : 8 ≤ n := by omega
            have hwin := fastWindowInterior_of_isSecure (m := 8) hn hn8 (n - 1) hS'
            have hidx : ∀ i : Fin 8,
                colMask S' ⟨(n - 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩ =
                  if hi : i.val = 0 then colMask S' ⟨n - 1, by omega⟩
                  else colMask S' ⟨i.val - 1, by omega⟩ := fun i ↦ by
              have := i.isLt
              split_ifs with hi
              · congr 1; exact Fin.ext (by simp [hi, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
              · congr 1; refine Fin.ext ?_; dsimp only
                rw [show n - 1 + i.val = (i.val - 1) + 1 * n by omega,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hlist : (List.ofFn fun i : Fin 8 ↦
                colMask S' ⟨(n - 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩) =
              [colMask S' ⟨n - 1, by omega⟩, colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩,
                colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩,
                colMask S' ⟨5, by omega⟩, colMask S' ⟨6, by omega⟩] := by
              rw [show (fun i : Fin 8 ↦ colMask S' ⟨(n - 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩) =
                fun i : Fin 8 ↦ if hi : i.val = 0 then colMask S' ⟨n - 1, by omega⟩
                  else colMask S' ⟨i.val - 1, by omega⟩ from funext hidx]
              simp [List.ofFn_succ]
            rw [hlist] at hwin
            rcases six_window_period_of_mem (hm1 0 (by omega)) (hm1 1 (by omega))
                (hm1 2 (by omega)) (hm1 3 (by omega)) (hm1 4 (by omega)) (hm1 5 (by omega))
                (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 3 (by omega))
                (hne 4 (by omega)) with heq | hall
            · exact heq
            · exact Bool.noConfusion (hwin.symm.trans (hall _ _))

/-- Adjacent columns in a size-`(k + 1)` secure dominating set of `P_3 □ C_k` (`k = 8` or `10 ≤ k`)
cannot have identical `colFinset` (cutting between them yields a size-`(k + 1)` secure dominating
set on `P_3 □ P_k`, contradicting $\gamma_s(P_3 \mathbin{\square} P_k) = k + 2$). -/
theorem colFinset_ne_succ_of_card_eq_succ_p3 {k : ℕ} (hk : k = 8 ∨ 10 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (i : Fin k) :
    colFinset S i ≠ colFinset S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  intro hsame
  have hcut := cycle_cut_same_col (by omega) hS i hsame
  have hp := secureDominationNumber_pathGraph_three_boxProd_pathGraph (n := k) (by omega)
  simp only [show ¬ (k ≤ 7 ∨ k = 9) by omega, ite_false] at hp
  omega

/-- Specialization of Theorem `\label{thm-111111}` when `|S| = k + 1` and `k = 8` or `10 ≤ k`
(where adjacent distinctness is automatic by `colFinset_ne_succ_of_card_eq_succ_p3`). -/
theorem colFinset_add_three_eq_of_six_type_one_card_eq_succ {k : ℕ} (hk : k = 8 ∨ 10 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ = 1) :
    colFinset S ⟨s % k, Nat.mod_lt _ (by omega)⟩ =
      colFinset S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ := by
  refine colFinset_add_three_eq_of_six_type_one (by omega) s hS ht fun j ↦ ?_
  have h := colFinset_ne_succ_of_card_eq_succ_p3 hk hS hcard
    ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩
  convert h using 2
  exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])

/-- Counterexample on $P_3 \mathbin{\square} C_7$ showing that Theorem `\label{thm-111111}` fails
without the proof's adjacent-distinctness condition: `finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` has
size `8`, six consecutive type-`1` copies starting at `s = 6` (`[4, 1, 2, 2, 1, 4]` at columns
`6, 0, 1, 2, 3, 4`), and distinct first and fourth copies (`{2} ≠ {1}`). -/
theorem exists_pattern_111111_colFinset_ne_fin7 :
    ∃ S : Finset (Fin 3 × Fin 7),
      IsSecureDominatingSet (pathGraph 3 □ cycleGraph 7) (S : Set (Fin 3 × Fin 7)) ∧
      S.card = 8 ∧
      (∀ j : Fin 6, colType S ⟨(6 + j.val) % 7, by omega⟩ = 1) ∧
      colFinset S ⟨6 % 7, by omega⟩ ≠ colFinset S ⟨(6 + 3) % 7, by omega⟩ := by
  refine ⟨finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4], isSecureDominatingSet_finsetOfCycleCols rfl,
    by rw [card_finsetOfCols]; rfl, fun j ↦ ?_, ?_⟩
  · rw [colType_finsetOfCols]; fin_cases j <;> decide
  · decide

/-- Corollary `\label{cor-P3Cnthreedifferent}` for six consecutive distinct type-`1` copies:
the first three copies `s, s + 1, s + 2` (modulo `n`, `3 ≤ n`) contain pairwise distinct vertices
in `S`. -/
theorem pairwise_colFinset_ne_of_six_type_one {n : ℕ} (hn : 3 ≤ n) (s : ℕ)
    {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n)))
    (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % n, Nat.mod_lt _ (by omega)⟩ = 1)
    (hdist : ∀ j : Fin 5,
      colFinset S ⟨(s + j.val) % n, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :
    colFinset S ⟨s % n, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 1) % n, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨(s + 1) % n, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % n, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨s % n, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hper := colFinset_add_three_eq_of_six_type_one hn s hS ht hdist
  refine ⟨by simpa using hdist 0, by simpa [Nat.add_assoc] using hdist 1, ?_⟩
  rw [hper]
  exact fun h ↦ hdist 2 (by simpa [Nat.add_assoc] using h.symm)

/-- Specialization of `pairwise_colFinset_ne_of_six_type_one` when `|S| = k + 1` and
`k = 8` or `10 ≤ k`. -/
theorem pairwise_colFinset_ne_of_six_type_one_card_eq_succ {k : ℕ} (hk : k = 8 ∨ 10 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ = 1) :
    colFinset S ⟨s % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ ∧
      colFinset S ⟨s % k, Nat.mod_lt _ (by omega)⟩ ≠
        colFinset S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ := by
  refine pairwise_colFinset_ne_of_six_type_one (by omega) s hS ht fun j ↦ ?_
  have h := colFinset_ne_succ_of_card_eq_succ_p3 hk hS hcard
    ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩
  convert h using 2
  exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod])

/-- Counterexample on $P_3 \mathbin{\square} C_7$ ($7 \equiv 1 \pmod{3}$) showing that Corollary
`\label{cor-P3Cnthreedifferent}` fails at $k = 7$: `finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` has
$|S| = 8 = k + 1$, four consecutive type-`1` copies at `0, 1, 2, 3`, and identical second and third
copies (`colFinset S 1 = colFinset S 2 = {1}`). -/
theorem exists_pattern_1111_colFinset_eq_fin7 :
    ∃ S : Finset (Fin 3 × Fin 7),
      IsSecureDominatingSet (pathGraph 3 □ cycleGraph 7) (S : Set (Fin 3 × Fin 7)) ∧
      S.card = 7 + 1 ∧
      (∀ j : Fin 4, colType S ⟨j.val % 7, by omega⟩ = 1) ∧
      colFinset S ⟨1 % 7, by omega⟩ = colFinset S ⟨2 % 7, by omega⟩ := by
  refine ⟨finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4], isSecureDominatingSet_finsetOfCycleCols rfl,
    by rw [card_finsetOfCols]; rfl, fun j ↦ ?_, ?_⟩
  · rw [colType_finsetOfCols]; fin_cases j <;> decide
  · decide

private lemma not_all_type_one_fin1 :
    ∀ m₀ ∈ ({1, 2, 4} : Finset (Fin 8)), checkCycleCols ![m₀] = false := by
  decide

private lemma not_all_type_one_fin2 :
    ∀ m₀ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)),
      checkCycleCols ![m₀, m₁] = false := by
  decide

/-- Corollary `\label{cor-P3Cn0mod3}`: if `S` is a secure dominating set of
$P_3 \mathbin{\square} C_k$ in which every copy of $P_3$ has type `1`, then
$k \equiv 0 \pmod{3}$. -/
theorem mod_three_eq_zero_of_forall_colType_one {k : ℕ}
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hall : ∀ i : Fin k, colType S i = 1) :
    k % 3 = 0 := by
  match k with
  | 0 => rfl
  | 1 =>
    have hsec := checkCycleCols_of_isSecure hS
    rw [show colMask S = ![colMask S 0] by ext i; fin_cases i; rfl] at hsec
    exact Bool.noConfusion (hsec.symm.trans
      (not_all_type_one_fin1 _ (colMask_mem_type1_iff.mpr (hall 0))))
  | 2 =>
    have hsec := checkCycleCols_of_isSecure hS
    rw [show colMask S = ![colMask S 0, colMask S 1] by ext i; fin_cases i <;> rfl] at hsec
    exact Bool.noConfusion (hsec.symm.trans
      (not_all_type_one_fin2 _ (colMask_mem_type1_iff.mpr (hall 0))
        _ (colMask_mem_type1_iff.mpr (hall 1))))
  | 3 => rfl
  | m + 4 =>
    have hcard : S.card = m + 4 := by
      rw [← sum_colType_eq_card]; simp [hall]
    have hadj : ∀ s : ℕ,
        colFinset S ⟨s % (m + 4), Nat.mod_lt _ (by omega)⟩ ≠
          colFinset S ⟨(s + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ := fun s hsame ↦ by
      have hcut := cycle_cut_same_col (by omega) hS ⟨s % (m + 4), Nat.mod_lt _ (by omega)⟩
        (by convert hsame using 2; exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod]))
      have hge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph
        (n := m + 4) (by omega)
      omega
    have hper : ∀ s : ℕ,
        colFinset S ⟨s % (m + 4), Nat.mod_lt _ (by omega)⟩ =
          colFinset S ⟨(s + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩ := fun s ↦
      colFinset_add_three_eq_of_six_type_one (by omega) s hS (fun _ ↦ hall _)
        fun j ↦ by simpa [Nat.add_assoc] using hadj (s + j.val)
    have hper_mul : ∀ s q : ℕ,
        colFinset S ⟨(s + 3 * q) % (m + 4), Nat.mod_lt _ (by omega)⟩ =
          colFinset S ⟨s % (m + 4), Nat.mod_lt _ (by omega)⟩ := by
      intro s q; induction q with
      | zero => simp
      | succ q ih =>
        rw [show s + 3 * (q + 1) = s + 3 * q + 3 by ring]
        exact (hper (s + 3 * q)).symm.trans ih
    have hpw := pairwise_colFinset_ne_of_six_type_one (by omega) 0 hS (fun _ ↦ hall _)
      fun j ↦ by simpa using hadj j.val
    rcases (show (m + 4) % 3 = 0 ∨ (m + 4) % 3 = 1 ∨ (m + 4) % 3 = 2 by omega) with h0 | h1 | h2
    · exact h0
    · exfalso
      have heq := hper_mul 0 ((m + 4) / 3)
      have hne := hadj (m + 3)
      have hi1 : (⟨(0 + 3 * ((m + 4) / 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
          ⟨(m + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [show 0 + 3 * ((m + 4) / 3) = m + 3 by omega])
      have hi2 : (⟨(m + 3 + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
          ⟨0 % (m + 4), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [show m + 3 + 1 = m + 4 by omega, Nat.mod_self, Nat.zero_mod])
      rw [hi1] at heq; rw [hi2] at hne
      exact hne heq
    · exfalso
      have heq := hper_mul 2 ((m + 4) / 3)
      have hi1 : (⟨(2 + 3 * ((m + 4) / 3)) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
          ⟨0 % (m + 4), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [show 2 + 3 * ((m + 4) / 3) = m + 4 by omega,
          Nat.mod_self, Nat.zero_mod])
      rw [hi1] at heq
      exact hpw.2.2 heq

end PeriodicityAndCorollaries

/-! ### 3. Staircase Smoothing and Forbidden `111111111` Pattern (`\label{lem-P3Cn1s}`) -/

section StaircaseSmoothing

lemma colMask_map_cylRowFlip {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colMask (S.map (cylRowFlip n).toEquiv.toEmbedding) c =
      ![0, 4, 2, 6, 1, 5, 3, 7] (colMask S c) := by
  apply finsetOfMask_inj
  rw [← colFinset_eq_finsetOfMask, colFinset_map_cylRowFlip, colFinset_eq_finsetOfMask]
  generalize colMask S c = m
  revert m; decide

lemma colMask_map_cylColRot {n : ℕ} (hn : 0 < n) (s : ℕ)
    (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colMask (S.map (cylColRot n s).toEquiv.toEmbedding) j =
      colMask S ⟨(s + j.val) % n, Nat.mod_lt _ hn⟩ := by
  apply finsetOfMask_inj
  rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, colFinset_map_cylColRot hn s S j]

lemma colMask_map_cylColRev {n : ℕ} (S : Finset (Fin 3 × Fin n)) (j : Fin n) :
    colMask (S.map (cylColRev n).toEquiv.toEmbedding) j = colMask S j.rev := by
  apply finsetOfMask_inj
  rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, colFinset_map_cylColRev]

lemma typeCount_map_cylRowFlip {n : ℕ} (S : Finset (Fin 3 × Fin n)) (t : ℕ) :
    typeCount (S.map (cylRowFlip n).toEquiv.toEmbedding) t = typeCount S t := by
  rw [typeCount_def, typeCount_def]
  congr 1; ext i; simp [colType_map_cylRowFlip]

lemma typeCount_map_cylColRev {n : ℕ} (S : Finset (Fin 3 × Fin n)) (t : ℕ) :
    typeCount (S.map (cylColRev n).toEquiv.toEmbedding) t = typeCount S t := by
  rw [typeCount_def, typeCount_def]
  refine Finset.card_bij (fun j _ ↦ j.rev)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hj).2; rwa [colType_map_cylColRev] at this⟩)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun i hi ↦ ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [colType_map_cylColRev, Fin.rev_rev]; exact (Finset.mem_filter.mp hi).2⟩, Fin.rev_rev i⟩)

private lemma type1_triple_or_flip {m₀ m₁ m₂ : Fin 8}
    (h0 : m₀ ∈ ({1, 2, 4} : Finset (Fin 8)))
    (h1 : m₁ ∈ ({1, 2, 4} : Finset (Fin 8)))
    (h2 : m₂ ∈ ({1, 2, 4} : Finset (Fin 8)))
    (h01 : m₀ ≠ m₁) (h12 : m₁ ≠ m₂) (h02 : m₀ ≠ m₂) :
    ((m₀, m₁, m₂) = (2, 4, 1) ∨ (m₀, m₁, m₂) = (1, 2, 4) ∨ (m₀, m₁, m₂) = (4, 1, 2)) ∨
    (let f : Fin 8 → Fin 8 := ![0, 4, 2, 6, 1, 5, 3, 7]
     (f m₀, f m₁, f m₂) = (2, 4, 1) ∨ (f m₀, f m₁, f m₂) = (1, 2, 4) ∨
       (f m₀, f m₁, f m₂) = (4, 1, 2)) := by
  revert m₀ m₁ m₂ h0 h1 h2 h01 h12 h02; decide

private lemma nine_124_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₇ ↦ (m₇ == 2) ||
      (List.finRange 8).all (fun m₈ ↦ (List.finRange 8).all (fun x ↦
        !(fastWindowInterior [1, 2, 4, 1, 2, 4, 1, m₇, m₈, x])))) = true := by
  decide

private lemma nine_412_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₇ ↦ ([1, 2, 4] : List (Fin 8)).all (fun m₈ ↦
      ((m₇ == 1) && (m₈ == 2)) ||
        (List.finRange 8).all (fun x ↦
          !(fastWindowInterior [4, 1, 2, 4, 1, 2, 4, m₇, m₈, x])))) = true := by
  decide

private def staircaseFinset {k : ℕ} : Finset (Fin 3 × Fin k) :=
  Finset.univ.filter fun x ↦ x.1.val + 1 ≤ x.2.val ∧ x.2.val ≤ x.1.val + 3

private def stairEquiv {k : ℕ} (hk : 10 ≤ k) :
    ↑(((staircaseFinset (k := k) : Finset (Fin 3 × Fin k)) : Set (Fin 3 × Fin k))ᶜ) ≃
      Fin 3 × Fin (k - 3) where
  toFun x :=
    if hc : x.1.2.val ≤ x.1.1.val then
      (x.1.1, ⟨x.1.2.val, by have := x.1.1.isLt; omega⟩)
    else
      (x.1.1, ⟨x.1.2.val - 3, by
        have := x.1.1.isLt; have := x.1.2.isLt
        have hx : ¬ (x.1.1.val + 1 ≤ x.1.2.val ∧ x.1.2.val ≤ x.1.1.val + 3) := by
          simpa [staircaseFinset] using x.2
        omega⟩)
  invFun y :=
    if hj : y.2.val ≤ y.1.val then
      ⟨(y.1, ⟨y.2.val, by omega⟩), by simp [staircaseFinset]; omega⟩
    else
      ⟨(y.1, ⟨y.2.val + 3, by have := y.2.isLt; omega⟩), by simp [staircaseFinset]; omega⟩
  left_inv := fun ⟨⟨r, c⟩, hx⟩ ↦ by
    have := r.isLt; have := c.isLt
    have hx' : ¬ (r.val + 1 ≤ c.val ∧ c.val ≤ r.val + 3) := by simpa [staircaseFinset] using hx
    dsimp only
    by_cases hc : c.val ≤ r.val
    · simp [hc]
    · have hnot : ¬ c.val - 3 ≤ r.val := by omega
      simp only [hc, dite_false, hnot]
      ext <;> [rfl; (dsimp only; omega)]
  right_inv := fun ⟨r, j⟩ ↦ by
    have := r.isLt; have := j.isLt
    dsimp only
    by_cases hj : j.val ≤ r.val
    · simp [hj]
    · have hnot : ¬ j.val + 3 ≤ r.val := by omega
      simp only [hj, dite_false, hnot]
      ext <;> [rfl; (dsimp only; omega)]

private lemma staircase_contract {k : ℕ} (hk : 10 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hm : ∀ j : Fin 7, colMask S ⟨j.val, by omega⟩ = (![2, 4, 1, 2, 4, 1, 2] : Fin 7 → Fin 8) j) :
    secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) + 3 ≤ S.card := by
  let U : Finset (Fin 3 × Fin k) := staircaseFinset
  have hmem_col : ∀ (r : Fin 3) (j : Fin 7),
      (r, ⟨j.val, by omega⟩) ∈ S ↔
        maskMem ((![2, 4, 1, 2, 4, 1, 2] : Fin 7 → Fin 8) j) r = true := by
    intro r j
    rw [← hm j, maskMem_colMask, decide_eq_true_eq]
  have hUS_eq : U ∩ S = {(0, ⟨2, by omega⟩), (1, ⟨3, by omega⟩), (2, ⟨4, by omega⟩)} := by
    ext ⟨r, c⟩
    simp only [U, staircaseFinset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hcS⟩
      have := r.isLt; have hc7 : c.val < 7 := by omega
      have hmem : maskMem ((![2, 4, 1, 2, 4, 1, 2] : Fin 7 → Fin 8) ⟨c.val, hc7⟩) r = true :=
        (hmem_col r ⟨c.val, hc7⟩).mp hcS
      generalize hj : (⟨c.val, hc7⟩ : Fin 7) = j at hmem
      have hjv : c.val = j.val := congrArg Fin.val hj
      rw [hjv] at hlo hhi ⊢
      fin_cases r <;> fin_cases j <;> dsimp at hlo hhi hmem ⊢ <;>
        first | omega | (revert hmem; decide)
    · rintro (⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        convert (hmem_col 0 2).mpr (by decide) using 1
        exact Prod.ext (Fin.ext hr) (Fin.ext hc)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        convert (hmem_col 1 3).mpr (by decide) using 1
        exact Prod.ext (Fin.ext hr) (Fin.ext hc)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        convert (hmem_col 2 4).mpr (by decide) using 1
        exact Prod.ext (Fin.ext hr) (Fin.ext hc)
  have hcardU : (U ∩ S).card = 3 := by
    rw [hUS_eq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  have hU : ∀ a ∈ U, ∀ b ∉ U, (pathGraph 3 □ cycleGraph k).Adj a b → a ∉ S := by
    intro a haU b hbU hadj haS
    have haUS : a ∈ U ∩ S := Finset.mem_inter.mpr ⟨haU, haS⟩
    rw [hUS_eq] at haUS
    rcases b with ⟨rb, cb⟩
    have := rb.isLt; have := cb.isLt
    simp only [U, staircaseFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hbU
    rcases Finset.mem_insert.mp haUS with rfl | haUS
    · rw [cyl_adj_iff_val (by omega)] at hadj; dsimp only at hadj
      rw [show (2 + (k - 1)) % k = 1 by
        rw [show 2 + (k - 1) = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)],
        Nat.mod_eq_of_lt (by omega : 2 + 1 < k)] at hadj
      dsimp at hadj; omega
    · rcases Finset.mem_insert.mp haUS with rfl | haUS
      · rw [cyl_adj_iff_val (by omega)] at hadj; dsimp only at hadj
        rw [show (3 + (k - 1)) % k = 2 by
          rw [show 3 + (k - 1) = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)],
          Nat.mod_eq_of_lt (by omega : 3 + 1 < k)] at hadj
        dsimp at hadj; omega
      · rw [Finset.mem_singleton] at haUS; subst haUS
        rw [cyl_adj_iff_val (by omega)] at hadj; dsimp only at hadj
        rw [show (4 + (k - 1)) % k = 3 by
          rw [show 4 + (k - 1) = 3 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)],
          Nat.mod_eq_of_lt (by omega : 4 + 1 < k)] at hadj
        dsimp at hadj; omega
  have htrim := secureDominationNumber_induce_compl_add_card_le (U := U) hS hU
  let e := stairEquiv hk
  let G_sub : SimpleGraph (Fin 3 × Fin (k - 3)) :=
    ((pathGraph 3 □ cycleGraph k).induce ((U : Set (Fin 3 × Fin k))ᶜ)).comap e.symm
  let iso : (pathGraph 3 □ cycleGraph k).induce ((U : Set (Fin 3 × Fin k))ᶜ) ≃g G_sub :=
    { toEquiv := e
      map_rel_iff' := by intro x y; change G_sub.Adj (e x) (e y) ↔ _; simp [G_sub] }
  have hle : G_sub ≤ pathGraph 3 □ cycleGraph (k - 3) := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hadj
    have := r₁.isLt; have := r₂.isLt; have := j₁.isLt; have := j₂.isLt
    change (pathGraph 3 □ cycleGraph k).Adj (e.symm (r₁, j₁)).1 (e.symm (r₂, j₂)).1 at hadj
    rw [cyl_adj_iff_val (by omega)]
    dsimp [e, stairEquiv] at hadj
    by_cases h1 : j₁.val ≤ r₁.val <;> by_cases h2 : j₂.val ≤ r₂.val <;>
      simp only [h1, h2, dite_true, dite_false] at hadj <;>
      rw [cyl_adj_iff_val (by omega)] at hadj <;> dsimp only at hadj
    · rcases hadj with ⟨hr, hc⟩ | ⟨hc | hc, hr⟩
      · exact Or.inl ⟨hr, hc⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hc
        exact Or.inr ⟨Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hr⟩
      · by_cases hj10 : j₁.val = 0
        · rw [hj10, zero_add, Nat.mod_eq_of_lt (by omega)] at hc; omega
        · rw [show j₁.val + (k - 1) = (j₁.val - 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc
          exact Or.inr ⟨Or.inr (by
            rw [show j₁.val + (k - 3 - 1) = (j₁.val - 1) + 1 * (k - 3) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega), hr⟩
    · rcases hadj with ⟨hr, hc⟩ | ⟨hc | hc, hr⟩
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · by_cases hj10 : j₁.val = 0
        · rw [hj10, zero_add, Nat.mod_eq_of_lt (by omega)] at hc
          exact Or.inr ⟨Or.inr (by
            rw [hj10, zero_add, Nat.mod_eq_of_lt (by omega)]; omega), hr⟩
        · rw [show j₁.val + (k - 1) = (j₁.val - 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
    · rcases hadj with ⟨hr, hc⟩ | ⟨hc | hc, hr⟩
      · omega
      · by_cases hj1_last : j₁.val + 3 + 1 = k
        · rw [hj1_last, Nat.mod_self] at hc
          exact Or.inr ⟨Or.inl (by rw [hc, show j₁.val + 1 = k - 3 by omega, Nat.mod_self]), hr⟩
        · rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
      · rw [show j₁.val + 3 + (k - 1) = (j₁.val + 2) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
    · rcases hadj with ⟨hr, hc⟩ | ⟨hc | hc, hr⟩
      · exact Or.inl ⟨hr, by omega⟩
      · by_cases hj1_last : j₁.val + 3 + 1 = k
        · rw [hj1_last, Nat.mod_self] at hc; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hc
          exact Or.inr ⟨Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hr⟩
      · rw [show j₁.val + 3 + (k - 1) = (j₁.val + 2) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hc
        exact Or.inr ⟨Or.inr (by
          rw [show j₁.val + (k - 3 - 1) = (j₁.val - 1) + 1 * (k - 3) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega), hr⟩
  have hanti := secureDominationNumber_anti hle
  rw [← Iso.secureDominationNumber_eq iso] at hanti
  omega

private lemma not_nine_aligned {k : ℕ} (hk : 10 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (ht : ∀ j : Fin 9, colType S ⟨j.val, by omega⟩ = 1)
    (horient : (colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩) =
        (2, 4, 1) ∨
      (colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩) = (1, 2, 4) ∨
      (colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩) = (4, 1, 2)) :
    False := by
  have hper : ∀ s : ℕ, (hs : s ≤ 3) →
      colMask S ⟨s, by omega⟩ = colMask S ⟨s + 3, by omega⟩ := fun s hs ↦ by
    apply finsetOfMask_inj
    rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask]
    have h := colFinset_add_three_eq_of_six_type_one_card_eq_succ (Or.inr hk) s hS hcard
      fun j ↦ by
        convert ht ⟨s + j.val, by omega⟩ using 2
        exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega))
    convert h using 2 <;> exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have hm03 := hper 0 (by omega)
  have hm14 := hper 1 (by omega)
  have hm25 := hper 2 (by omega)
  have hm36 := hper 3 (by omega)
  have hm7_t1 : colMask S ⟨7, by omega⟩ ∈ ([1, 2, 4] : List (Fin 8)) :=
    mem_t1_list (colMask_mem_type1_iff.mpr (ht 7))
  have hm8_t1 : colMask S ⟨8, by omega⟩ ∈ ([1, 2, 4] : List (Fin 8)) :=
    mem_t1_list (colMask_mem_type1_iff.mpr (ht 8))
  have hwin := fastWindowInterior_of_isSecure (m := 10) (by omega) hk 0 hS
  have hwin_eq : (List.ofFn fun i : Fin 10 ↦
      colMask S ⟨(0 + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      [colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩,
        colMask S ⟨3, by omega⟩, colMask S ⟨4, by omega⟩, colMask S ⟨5, by omega⟩,
        colMask S ⟨6, by omega⟩, colMask S ⟨7, by omega⟩, colMask S ⟨8, by omega⟩,
        colMask S ⟨9, by omega⟩] := by
    rw [show (fun i : Fin 10 ↦ colMask S ⟨(0 + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      (fun i : Fin 10 ↦ colMask S ⟨i.val, by omega⟩) from
      funext fun i ↦ congrArg (colMask S) (Fin.ext (by
        have := i.isLt; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)))]
    simp [List.ofFn_succ]
  rw [hwin_eq] at hwin
  have hex_rot : ∃ b ≤ 2, ∀ j : Fin 7,
      colMask (S.map (cylColRot k b).toEquiv.toEmbedding) ⟨j.val, by omega⟩ =
        (![2, 4, 1, 2, 4, 1, 2] : Fin 7 → Fin 8) j := by
    rcases horient with h241 | h124 | h412
    · rcases Prod.mk.injEq .. |>.mp h241 with ⟨h0, h12⟩
      rcases Prod.mk.injEq .. |>.mp h12 with ⟨h1, h2⟩
      refine ⟨0, by omega, fun j ↦ ?_⟩
      have hj_eq : (⟨(0 + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val, by omega⟩ :=
        Fin.ext (by have := j.isLt; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
      rw [colMask_map_cylColRot (by omega), hj_eq]
      fin_cases j <;> simp_all
    · rcases Prod.mk.injEq .. |>.mp h124 with ⟨h0, h12⟩
      rcases Prod.mk.injEq .. |>.mp h12 with ⟨h1, h2⟩
      have h3 : colMask S ⟨3, by omega⟩ = 1 := hm03.symm.trans h0
      have h4 : colMask S ⟨4, by omega⟩ = 2 := hm14.symm.trans h1
      have h5 : colMask S ⟨5, by omega⟩ = 4 := hm25.symm.trans h2
      have h6 : colMask S ⟨6, by omega⟩ = 1 := hm36.symm.trans h3
      rw [h0, h1, h2, h3, h4, h5, h6] at hwin
      have h7 : colMask S ⟨7, by omega⟩ = 2 := by
        have hb := List.all_eq_true.mp nine_124_bool _ hm7_t1
        rcases Bool.or_eq_true _ _ |>.mp hb with heq | hall
        · exact beq_iff_eq.mp heq
        · have hf := List.all_eq_true.mp
            (List.all_eq_true.mp hall (colMask S ⟨8, by omega⟩) (List.mem_finRange _))
            (colMask S ⟨9, by omega⟩) (List.mem_finRange _)
          simp [hwin] at hf
      refine ⟨1, by omega, fun j ↦ ?_⟩
      have hj_eq : (⟨(1 + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1 + j.val, by omega⟩ :=
        Fin.ext (by have := j.isLt; dsimp only; exact Nat.mod_eq_of_lt (by omega : 1 + j.val < k))
      rw [colMask_map_cylColRot (by omega), hj_eq]
      fin_cases j <;> simp_all
    · rcases Prod.mk.injEq .. |>.mp h412 with ⟨h0, h12⟩
      rcases Prod.mk.injEq .. |>.mp h12 with ⟨h1, h2⟩
      have h3 : colMask S ⟨3, by omega⟩ = 4 := hm03.symm.trans h0
      have h4 : colMask S ⟨4, by omega⟩ = 1 := hm14.symm.trans h1
      have h5 : colMask S ⟨5, by omega⟩ = 2 := hm25.symm.trans h2
      have h6 : colMask S ⟨6, by omega⟩ = 4 := hm36.symm.trans h3
      rw [h0, h1, h2, h3, h4, h5, h6] at hwin
      have h78 : colMask S ⟨7, by omega⟩ = 1 ∧ colMask S ⟨8, by omega⟩ = 2 := by
        have hb := List.all_eq_true.mp
          (List.all_eq_true.mp nine_412_bool _ hm7_t1) _ hm8_t1
        rcases Bool.or_eq_true _ _ |>.mp hb with hand | hall
        · exact ⟨beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hand).1,
            beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hand).2⟩
        · have hf := List.all_eq_true.mp hall (colMask S ⟨9, by omega⟩) (List.mem_finRange _)
          simp [hwin] at hf
      obtain ⟨h7, h8⟩ := h78
      refine ⟨2, by omega, fun j ↦ ?_⟩
      have hj_eq : (⟨(2 + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨2 + j.val, by omega⟩ :=
        Fin.ext (by have := j.isLt; dsimp only; exact Nat.mod_eq_of_lt (by omega : 2 + j.val < k))
      rw [colMask_map_cylColRot (by omega), hj_eq]
      fin_cases j <;> simp_all
  obtain ⟨b, _, hb⟩ := hex_rot
  have hcon := staircase_contract hk (isSecure_map_cylColRot (s := b) hS) hb
  rw [Finset.card_map, hcard, hprev] at hcon
  omega

/-- Lemma `\label{lem-P3Cn1s}`: if `S` is a secure dominating set of $P_3 \mathbin{\square} C_k$
(`3 ≤ k`, $k \equiv 1 \pmod{3}$) with $|S| = k + 1$ and
$\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$, then `S` does not contain nine consecutive
copies of type `1` (`111111111`). -/
theorem not_pattern_nine_type_one {k : ℕ} (hk : 3 ≤ k) (hmod : k % 3 = 1) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    ¬ ∀ j : Fin 9, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
  intro ht
  by_cases hk4 : k = 4
  · subst hk4
    exact not_all_type_one_fin4_of_six hS s fun j ↦ ht ⟨j.val, by omega⟩
  · by_cases hk7 : k = 7
    · subst hk7
      have hle4 : secureDominationNumber (pathGraph 3 □ cycleGraph 4) ≤ 5 :=
        (secureDominationNumber_boxProd_cycleGraph_le_pathGraph _ 4).trans
          (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
      change secureDominationNumber (pathGraph 3 □ cycleGraph 4) = 6 at hprev
      omega
    · have hk10 : 10 ≤ k := by omega
      let S₁ := S.map (cylColRot k s).toEquiv.toEmbedding
      have hS₁ := isSecure_map_cylColRot (s := s) hS
      have hcard₁ : S₁.card = k + 1 := (Finset.card_map _).trans hcard
      have ht₁ : ∀ j : Fin 9, colType S₁ ⟨j.val, by omega⟩ = 1 := fun j ↦ by
        rw [colType_map_cylColRot (by omega)]; exact ht j
      have hpw := pairwise_colFinset_ne_of_six_type_one_card_eq_succ (Or.inr hk10) 0 hS₁ hcard₁
        fun j ↦ by
          convert ht₁ ⟨j.val, by omega⟩ using 2
          exact Fin.ext (by
            have := j.isLt; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
      have hne_mask : ∀ a b : Fin k, colFinset S₁ a ≠ colFinset S₁ b →
          colMask S₁ a ≠ colMask S₁ b := fun a b hne heq ↦
        hne (by rw [colFinset_eq_finsetOfMask, colFinset_eq_finsetOfMask, heq])
      have h01 : colMask S₁ ⟨0, by omega⟩ ≠ colMask S₁ ⟨1, by omega⟩ :=
        hne_mask _ _ (by
          convert hpw.1 using 2 <;>
            exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm))
      have h12 : colMask S₁ ⟨1, by omega⟩ ≠ colMask S₁ ⟨2, by omega⟩ :=
        hne_mask _ _ (by
          convert hpw.2.1 using 2 <;>
            exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm))
      have h02 : colMask S₁ ⟨0, by omega⟩ ≠ colMask S₁ ⟨2, by omega⟩ :=
        hne_mask _ _ (by
          convert hpw.2.2 using 2 <;>
            exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm))
      rcases type1_triple_or_flip
          (colMask_mem_type1_iff.mpr (ht₁ 0))
          (colMask_mem_type1_iff.mpr (ht₁ 1))
          (colMask_mem_type1_iff.mpr (ht₁ 2))
          (by simpa using h01) (by simpa using h12) (by simpa using h02) with hor | hflip
      · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hor
        exact not_nine_aligned hk10 hS₁ hcard₁ hprev ht₁ hor
      · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hflip
        refine not_nine_aligned hk10 (S := S₁.map (cylRowFlip k).toEquiv.toEmbedding)
          (isSecure_map_cylRowFlip hS₁)
          ((Finset.card_map _).trans hcard₁) hprev
          (fun j ↦ by rw [colType_map_cylRowFlip]; exact ht₁ j) ?_
        rw [colMask_map_cylRowFlip, colMask_map_cylRowFlip, colMask_map_cylRowFlip]
        exact hflip

end StaircaseSmoothing

end Papers.arxiv_2103_01406
