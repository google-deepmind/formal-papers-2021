module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.ParallelMerging

import Mathlib.Tactic

/-!
# 1D Path Cubical Complexes, Naive Merge Counterexample, and `ThmRef{NEJCHCB}` Erratum Witness

This module constructs the canonical embedding of integer path intervals `[a, b]` into the Boolean
cube `{false, true} ^ ℕ`, establishes exact algebraic formulas for their joins, meets, `1`-stars,
and iterated `n`-neighborhoods, and formalizes:

- **Example `YIH` (`example_naiveMerge_failure`)**: the 4-vertex path complex with vertex values
  `[1, 3, 4, 2]`, proving that the naive merge `V_PLS(U) ∪ V_PLS(W)` strictly differs from
  `V_PLS(K)` because of the extra pair `(v₂ ≤ e₁) ∈ V_PLS(U) \ V_PLS(K)`.
- **Counterexample to the raw first display of `ThmRef{NEJCHCB}`**: on `K = pathComplex 0 8 = U ⊔ W`
  with `U = pathComplex 0 4`, `W = pathComplex 3 8`, `k = 1`, and `V = processLowerStars · g` for
  a strictly monotone vertex function `g`, the rightmost pair `(v₈ ≤ e₇)` lies in `V K` and
  `V(W[1])`, yet is excluded by the raw first formula because `U[3] ⊓ W[3] = pathComplex 0 7`
  omits vertex `v₈`.

## Source correspondence

- Example `YIH` (`stubbornly.tex`): `example_naiveMerge_failure`.
- Theorem `NEJCHCB` first-formula erratum (`stubbornly.tex`,
  lines 655–657 and 683): `not_parallel_merging_first_formula_raw`.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

section PathComplex1D

/-- Canonical vertex `k ↦ decide (k < n)` of the 1D integer path into `{false, true} ^ ℕ`. -/
def pathVertex (n : ℕ) : ℕ → Bool := fun k ↦ decide (k < n)

/-- Canonical `1`-cell `[n, n + 1]` in `{false, true} ^ ℕ` whose unique free coordinate is `n`. -/
def pathEdge (n : ℕ) : Subcube ℕ where
  coeff k := if k < n then some true else if k = n then none else some false

@[simp]
theorem pathEdge_apply (n k : ℕ) :
    (pathEdge n) k = if k < n then some true else if k = n then none else some false := rfl

theorem pathVertex_injective : Function.Injective pathVertex := by
  intro m n hmn
  wlog hlt : m < n
  · rcases lt_trichotomy m n with h | rfl | h
    · exact (hlt h).elim
    · rfl
    · exact (this hmn.symm h).symm
  have hm := congrFun hmn m
  simp [pathVertex, hlt] at hm

@[simp]
theorem pathVertex_inj_iff (m n : ℕ) : pathVertex m = pathVertex n ↔ m = n :=
  pathVertex_injective.eq_iff

theorem pathEdge_freeSet (n : ℕ) : (pathEdge n).freeSet = {n} := by
  ext k
  rw [Subcube.mem_freeSet_iff, pathEdge_apply]
  split_ifs with h1 h2
  · simp [Nat.ne_of_lt h1]
  · simp [h2]
  · simp [h2]

theorem pathEdge_isFiniteDim (n : ℕ) : (pathEdge n).IsFiniteDim := by
  rw [Subcube.isFiniteDim_iff, pathEdge_freeSet]
  exact Set.finite_singleton n

@[simp]
theorem pathEdge_dim (n : ℕ) : (pathEdge n).dim = 1 := by
  have hfin := pathEdge_isFiniteDim n
  rw [← hfin.card_freeFinset]
  have hfe : hfin.freeFinset = {n} := by
    ext k
    rw [Subcube.mem_freeFinset_iff, pathEdge_apply, Finset.mem_singleton]
    split_ifs with h1 h2
    · simp [Nat.ne_of_lt h1]
    · simp [h2]
    · simp [h2]
  rw [hfe, Finset.card_singleton]

theorem pathEdge_injective : Function.Injective pathEdge := by
  intro m n hmn
  have hfs : (pathEdge m).freeSet = (pathEdge n).freeSet := congrArg Subcube.freeSet hmn
  rw [pathEdge_freeSet, pathEdge_freeSet, Set.singleton_eq_singleton_iff] at hfs
  exact hfs

@[simp]
theorem pathEdge_inj_iff (m n : ℕ) : pathEdge m = pathEdge n ↔ m = n :=
  pathEdge_injective.eq_iff

theorem vertex_pathVertex_ne_pathEdge (m n : ℕ) :
    Subcube.vertex (pathVertex m) ≠ pathEdge n := by
  intro h
  have hfs := congrArg Subcube.freeSet h
  rw [Subcube.freeSet_vertex, pathEdge_freeSet] at hfs
  exact Set.singleton_ne_empty n hfs.symm

theorem pathVertex_le_pathEdge_left (n : ℕ) : Subcube.vertex (pathVertex n) ≤ pathEdge n := by
  intro k b hk
  rw [pathEdge_apply] at hk
  split_ifs at hk with h1 h2
  · cases hk; simp [pathVertex, h1]
  · cases hk; simp [pathVertex, h1]

theorem pathVertex_le_pathEdge_right (n : ℕ) :
    Subcube.vertex (pathVertex (n + 1)) ≤ pathEdge n := by
  intro k b hk
  rw [pathEdge_apply] at hk
  split_ifs at hk with h1 h2
  · cases hk; have hlt : k < n + 1 := Nat.lt_succ_of_lt h1; simp [pathVertex, hlt]
  · cases hk
    have hge : n + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2))
    simp [pathVertex, Nat.not_lt.mpr hge]

theorem mem_verts_pathEdge_iff (n : ℕ) (x : ℕ → Bool) :
    x ∈ (pathEdge n).verts ↔ x = pathVertex n ∨ x = pathVertex (n + 1) := by
  rw [← Subcube.vertex_le_iff]
  constructor
  · intro hx
    cases hx0 : x n with
    | false =>
      left; ext k
      rcases lt_trichotomy k n with h | rfl | h
      · have hk := hx k true (by rw [pathEdge_apply]; simp [h])
        simpa [pathVertex, h] using hk
      · simp [pathVertex, hx0]
      · have hnot : ¬ k < n := Nat.not_lt.mpr h.le
        have hne : k ≠ n := Nat.ne_of_gt h
        have hk := hx k false (by rw [pathEdge_apply]; simp [hnot, hne])
        simpa [pathVertex, hnot] using hk
    | true =>
      right; ext k
      rcases lt_trichotomy k n with h | rfl | h
      · have hk := hx k true (by rw [pathEdge_apply]; simp [h])
        simpa [pathVertex, Nat.lt_succ_of_lt h] using hk
      · simp [pathVertex, hx0]
      · have hnot : ¬ k < n := Nat.not_lt.mpr h.le
        have hne : k ≠ n := Nat.ne_of_gt h
        have hge : n + 1 ≤ k := h
        have hk := hx k false (by rw [pathEdge_apply]; simp [hnot, hne])
        simpa [pathVertex, Nat.not_lt.mpr hge] using hk
  · rintro (rfl | rfl)
    · exact pathVertex_le_pathEdge_left n
    · exact pathVertex_le_pathEdge_right n

theorem le_pathEdge_iff {c : Subcube ℕ} {n : ℕ} :
    c ≤ pathEdge n ↔
      c = pathEdge n ∨ c = Subcube.vertex (pathVertex n) ∨
        c = Subcube.vertex (pathVertex (n + 1)) := by
  refine ⟨fun hcn ↦ ?_, fun h ↦ ?_⟩
  · have hfin : c.IsFiniteDim := (pathEdge_isFiniteDim n).mono hcn
    by_cases hn : n ∈ c.freeSet
    · left
      apply Subcube.ext
      intro k
      by_cases hkn : k = n
      · subst hkn
        rw [Subcube.mem_freeSet_iff.mp hn]
        simp [pathEdge_apply]
      · have hnot_mem : k ∉ (pathEdge n).freeSet := by
          rw [pathEdge_freeSet]; exact hkn
        obtain ⟨b, hb⟩ : ∃ b : Bool, (pathEdge n) k = some b := by
          cases hfk : (pathEdge n) k with
          | none => exact (hnot_mem (Subcube.mem_freeSet_iff.mpr hfk)).elim
          | some b => exact ⟨b, rfl⟩
        exact (hcn k b hb).trans hb.symm
    · have hdim0 : c.dim = 0 := by
        rw [← hfin.card_freeFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rw [Subcube.mem_freeFinset_iff] at hk
        have hkn := Subcube.freeSet_mono hcn hk
        rw [pathEdge_freeSet, Set.mem_singleton_iff] at hkn
        exact hn (hkn ▸ hk)
      obtain ⟨x, rfl⟩ := hfin.dim_eq_zero_iff.mp hdim0
      have hx_mem : x ∈ (pathEdge n).verts := Subcube.vertex_le_iff.mp hcn
      rcases (mem_verts_pathEdge_iff n x).mp hx_mem with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rcases h with rfl | rfl | rfl
    · exact le_rfl
    · exact pathVertex_le_pathEdge_left n
    · exact pathVertex_le_pathEdge_right n

/-- The 1D path cubical complex on integer coordinates `[a, b]` embedded in `{false, true} ^ ℕ`. -/
def pathComplex (a b : ℕ) : CubicalComplex ℕ where
  cells := {c : Subcube ℕ |
    (∃ i, a ≤ i ∧ i ≤ b ∧ c = Subcube.vertex (pathVertex i)) ∨
    (∃ i, a ≤ i ∧ i < b ∧ c = pathEdge i)}
  isFiniteDim_mem' := by
    rintro c (⟨i, _, _, rfl⟩ | ⟨i, _, _, rfl⟩)
    · exact Subcube.isFiniteDim_vertex _
    · exact pathEdge_isFiniteDim i
  down_closed' := by
    rintro c d (⟨i, hai, hib, rfl⟩ | ⟨i, hai, hib, rfl⟩) hdc
    · obtain rfl := Subcube.le_vertex_iff.mp hdc
      exact Or.inl ⟨i, hai, hib, rfl⟩
    · rcases le_pathEdge_iff.mp hdc with rfl | rfl | rfl
      · exact Or.inr ⟨i, hai, hib, rfl⟩
      · exact Or.inl ⟨i, hai, hib.le, rfl⟩
      · exact Or.inl ⟨i + 1, by omega, hib, rfl⟩

@[simp]
theorem mem_pathComplex_iff {a b : ℕ} {c : Subcube ℕ} :
    c ∈ pathComplex a b ↔
      (∃ i, a ≤ i ∧ i ≤ b ∧ c = Subcube.vertex (pathVertex i)) ∨
      (∃ i, a ≤ i ∧ i < b ∧ c = pathEdge i) := Iff.rfl

theorem mem_vertexSet_pathComplex_iff {a b : ℕ} {x : ℕ → Bool} :
    x ∈ (pathComplex a b).vertexSet ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ x = pathVertex i := by
  rw [CubicalComplex.mem_vertexSet_iff, mem_pathComplex_iff]
  constructor
  · rintro (⟨i, hai, hib, h⟩ | ⟨i, _, _, h⟩)
    · exact ⟨i, hai, hib, Subcube.vertex_injective h⟩
    · exfalso
      have hfs := congrArg Subcube.freeSet h
      rw [Subcube.freeSet_vertex, pathEdge_freeSet] at hfs
      exact Set.singleton_ne_empty i hfs.symm
  · rintro ⟨i, hai, hib, rfl⟩
    exact Or.inl ⟨i, hai, hib, rfl⟩

theorem pathComplex_sup {a b c d : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    pathComplex a b ⊔ pathComplex c d = pathComplex a d := by
  ext s
  simp only [CubicalComplex.mem_sup_iff, mem_pathComplex_iff]
  constructor
  · rintro ((⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩) | (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩))
    · exact Or.inl ⟨i, h1, h2.trans hbd, rfl⟩
    · exact Or.inr ⟨i, h1, lt_of_lt_of_le h2 hbd, rfl⟩
    · exact Or.inl ⟨i, hac.trans h1, h2, rfl⟩
    · exact Or.inr ⟨i, hac.trans h1, h2, rfl⟩
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
    · by_cases hib : i ≤ b
      · exact Or.inl (Or.inl ⟨i, h1, hib, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, by omega, h2, rfl⟩)
    · by_cases hib : i < b
      · exact Or.inl (Or.inr ⟨i, h1, hib, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, by omega, h2, rfl⟩)

theorem pathComplex_inf (a b c d : ℕ) :
    pathComplex a b ⊓ pathComplex c d = pathComplex (max a c) (min b d) := by
  ext s
  simp only [CubicalComplex.mem_inf_iff, mem_pathComplex_iff, le_min_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩, ⟨j, h3, h4, hj⟩ | ⟨j, h3, h4, hj⟩⟩
    · obtain rfl : j = i := pathVertex_injective (Subcube.vertex_injective hj.symm)
      exact Or.inl ⟨j, max_le h1 h3, ⟨h2, h4⟩, rfl⟩
    · exact (vertex_pathVertex_ne_pathEdge i j hj).elim
    · exact (vertex_pathVertex_ne_pathEdge j i hj.symm).elim
    · obtain rfl : j = i := pathEdge_injective hj.symm
      exact Or.inr ⟨j, max_le h1 h3, ⟨h2, h4⟩, rfl⟩
  · rintro (⟨i, h13, ⟨h2, h4⟩, rfl⟩ | ⟨i, h13, ⟨h2, h4⟩, rfl⟩)
    · exact ⟨Or.inl ⟨i, (le_max_left a c).trans h13, h2, rfl⟩,
        Or.inl ⟨i, (le_max_right a c).trans h13, h4, rfl⟩⟩
    · exact ⟨Or.inr ⟨i, (le_max_left a c).trans h13, h2, rfl⟩,
        Or.inr ⟨i, (le_max_right a c).trans h13, h4, rfl⟩⟩

theorem cubicalStar_pathComplex {lo a b hi : ℕ} (hloa : lo ≤ a) (hab : a ≤ b) (hbhi : b ≤ hi) :
    cubicalStar (pathComplex lo hi) (pathComplex a b) =
      pathComplex (max lo (a - 1)) (min hi (b + 1)) := by
  ext τ
  rw [mem_cubicalStar_iff]
  constructor
  · rintro ⟨_, σ, hσK, ⟨v, hvL, hvσ⟩, hτσ⟩
    rw [mem_vertexSet_pathComplex_iff] at hvL
    obtain ⟨j, haj, jbh, rfl⟩ := hvL
    rw [CubicalComplex.mem_cells_iff, mem_pathComplex_iff] at hσK
    rcases hσK with ⟨k, hlok, khik, rfl⟩ | ⟨k, hlok, khik, rfl⟩
    · have hjv : pathVertex j = pathVertex k := by simpa using hvσ
      obtain rfl : j = k := pathVertex_injective hjv
      obtain rfl := Subcube.le_vertex_iff.mp hτσ
      exact mem_pathComplex_iff.mpr (Or.inl ⟨j, by omega, by omega, rfl⟩)
    · rcases (mem_verts_pathEdge_iff k (pathVertex j)).mp hvσ with h | h
      · obtain rfl := pathVertex_injective h
        rcases le_pathEdge_iff.mp hτσ with rfl | rfl | rfl
        · exact mem_pathComplex_iff.mpr (Or.inr ⟨j, by omega, by omega, rfl⟩)
        · exact mem_pathComplex_iff.mpr (Or.inl ⟨j, by omega, by omega, rfl⟩)
        · exact mem_pathComplex_iff.mpr (Or.inl ⟨j + 1, by omega, by omega, rfl⟩)
      · obtain rfl : j = k + 1 := pathVertex_injective h
        rcases le_pathEdge_iff.mp hτσ with rfl | rfl | rfl
        · exact mem_pathComplex_iff.mpr (Or.inr ⟨k, by omega, by omega, rfl⟩)
        · exact mem_pathComplex_iff.mpr (Or.inl ⟨k, by omega, by omega, rfl⟩)
        · exact mem_pathComplex_iff.mpr (Or.inl ⟨k + 1, by omega, by omega, rfl⟩)
  · intro hτ
    rw [mem_pathComplex_iff] at hτ
    rcases hτ with ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩
    · by_cases hia : i < a
      · have hik : i + 1 = a := by omega
        refine ⟨mem_pathComplex_iff.mpr (Or.inl ⟨i, by omega, by omega, rfl⟩), pathEdge i,
          mem_pathComplex_iff.mpr (Or.inr ⟨i, by omega, by omega, rfl⟩),
          ⟨pathVertex (i + 1), mem_vertexSet_pathComplex_iff.mpr ⟨i + 1, by omega, by omega, rfl⟩,
            (mem_verts_pathEdge_iff i _).mpr (Or.inr rfl)⟩,
          pathVertex_le_pathEdge_left i⟩
      · by_cases hib : i ≤ b
        · refine ⟨mem_pathComplex_iff.mpr (Or.inl ⟨i, by omega, by omega, rfl⟩),
            Subcube.vertex (pathVertex i),
            mem_pathComplex_iff.mpr (Or.inl ⟨i, by omega, by omega, rfl⟩),
            ⟨pathVertex i, mem_vertexSet_pathComplex_iff.mpr ⟨i, by omega, hib, rfl⟩,
              by simp⟩, le_rfl⟩
        · have hik : i = b + 1 := by omega
          refine ⟨mem_pathComplex_iff.mpr (Or.inl ⟨i, by omega, by omega, rfl⟩),
            pathEdge (i - 1),
            mem_pathComplex_iff.mpr (Or.inr ⟨i - 1, by omega, by omega, rfl⟩),
            ⟨pathVertex (i - 1), mem_vertexSet_pathComplex_iff.mpr ⟨i - 1, by omega, by omega, rfl⟩,
              (mem_verts_pathEdge_iff (i - 1) _).mpr (Or.inl rfl)⟩,
            hik ▸ pathVertex_le_pathEdge_right b⟩
    · by_cases hia : i < a
      · have hik : i + 1 = a := by omega
        refine ⟨mem_pathComplex_iff.mpr (Or.inr ⟨i, by omega, by omega, rfl⟩), pathEdge i,
          mem_pathComplex_iff.mpr (Or.inr ⟨i, by omega, by omega, rfl⟩),
          ⟨pathVertex (i + 1), mem_vertexSet_pathComplex_iff.mpr ⟨i + 1, by omega, by omega, rfl⟩,
            (mem_verts_pathEdge_iff i _).mpr (Or.inr rfl)⟩, le_rfl⟩
      · by_cases hib : i ≤ b
        · refine ⟨mem_pathComplex_iff.mpr (Or.inr ⟨i, by omega, by omega, rfl⟩), pathEdge i,
            mem_pathComplex_iff.mpr (Or.inr ⟨i, by omega, by omega, rfl⟩),
            ⟨pathVertex i, mem_vertexSet_pathComplex_iff.mpr ⟨i, by omega, hib, rfl⟩,
              (mem_verts_pathEdge_iff i _).mpr (Or.inl rfl)⟩, le_rfl⟩
        · omega

theorem cubicalNbhd_pathComplex {lo a b hi : ℕ} (hloa : lo ≤ a) (hab : a ≤ b) (hbhi : b ≤ hi) :
    ∀ n : ℕ, cubicalNbhd (pathComplex lo hi) (pathComplex a b) n =
      pathComplex (max lo (a - n)) (min hi (b + n))
  | 0 => by
    simp only [cubicalNbhd_zero, Nat.sub_zero, Nat.add_zero]
    rw [max_eq_right hloa, min_eq_right hbhi]
  | n + 1 => by
    rw [cubicalNbhd_succ, cubicalNbhd_pathComplex hloa hab hbhi n,
      cubicalStar_pathComplex (le_max_left lo _) (by omega) (min_le_left hi _)]
    congr 1 <;> omega

theorem point_pathVertex_eq (x : ℕ) :
    CubicalComplex.point (pathVertex x) = pathComplex x x := by
  ext c
  simp only [CubicalComplex.mem_point_iff, mem_pathComplex_iff]
  constructor
  · rintro rfl; exact Or.inl ⟨x, le_rfl, le_rfl, rfl⟩
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
    · obtain rfl : i = x := by omega
      rfl
    · omega

theorem cubicalStar_point_pathComplex {lo x hi : ℕ} (hlox : lo ≤ x) (hxhi : x ≤ hi) :
    cubicalStar (pathComplex lo hi) (CubicalComplex.point (pathVertex x)) =
      pathComplex (max lo (x - 1)) (min hi (x + 1)) := by
  rw [point_pathVertex_eq]
  exact cubicalStar_pathComplex hlox le_rfl hxhi

end PathComplex1D

section Counterexamples

/-- Vertex prefix-count function `x ↦ ∑_{k < n} [x k = true]`, assigning value `i` to
`pathVertex i` for all `i ≤ n`. -/
def pathPrefixSum (n : ℕ) (x : ℕ → Bool) : ℝ :=
  ((Finset.range n).filter fun k ↦ x k).card

theorem pathPrefixSum_pathVertex {n i : ℕ} (hin : i ≤ n) :
    pathPrefixSum n (pathVertex i) = (i : ℝ) := by
  have hfilt : ((Finset.range n).filter fun k ↦ pathVertex i k) = Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, pathVertex, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_of_lt_of_le h hin, h⟩⟩
  rw [pathPrefixSum, hfilt, Finset.card_range]

theorem injOn_pathPrefixSum {a b n : ℕ} (hbn : b ≤ n) :
    Set.InjOn (pathPrefixSum n) (pathComplex a b).vertexSet := by
  intro x hx y hy hxy
  rw [mem_vertexSet_pathComplex_iff] at hx hy
  obtain ⟨i, _, hib, rfl⟩ := hx
  obtain ⟨j, _, hjb, rfl⟩ := hy
  rw [pathPrefixSum_pathVertex (hib.trans hbn), pathPrefixSum_pathVertex (hjb.trans hbn)] at hxy
  have hij : i = j := by exact_mod_cast hxy
  subst hij
  rfl

private theorem lex_irrefl_and_asymm : ∀ l₁ l₂ : List ℝ,
    List.Lex (· < ·) l₁ l₂ → ¬ (List.Lex (· < ·) l₂ l₁ ∨ l₁ = l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h1
    cases h1
    rintro (h2 | h2)
    · cases h2
    · exact absurd h2 (fun h ↦ by cases h)
  | cons x xs ih =>
    intro l₂ h1
    cases l₂ with
    | nil => cases h1
    | cons y ys =>
      rintro (h2 | h2)
      · cases h1 with
        | rel hxy => cases h2 with | rel hyx => linarith | cons => linarith
        | cons hxs =>
          cases h2 with
          | rel hyx => linarith
          | cons hys => exact ih ys hxs (Or.inl hys)
      · rcases List.cons.inj h2 with ⟨rfl, rfl⟩
        cases h1 with
        | rel hxx => exact lt_irrefl x hxx
        | cons hxs => exact ih xs hxs (Or.inr rfl)

private theorem lowerStarPairs_pathComplex_singleton {g : (ℕ → Bool) → ℝ} {lo hi x y : ℕ}
    (hlow : lowerStar (pathComplex lo hi) g (pathVertex x) =
      {Subcube.vertex (pathVertex x), pathEdge y})
    (hle : Subcube.vertex (pathVertex x) ≤ pathEdge y) :
    lowerStarPairs (pathComplex lo hi) g (pathVertex x) =
      {⟨Subcube.vertex (pathVertex x), pathEdge y, hle,
        by rw [pathEdge_dim, Subcube.dim_vertex]⟩} := by
  classical
  set L : Finset (Subcube ℕ) := {Subcube.vertex (pathVertex x), pathEdge y}
  have hlowL : lowerStar (pathComplex lo hi) g (pathVertex x) = (L : Set (Subcube ℕ)) := by
    simpa [L] using hlow
  rw [lowerStarPairs_eq_of_finset hlowL]
  have hvx : Subcube.vertex (pathVertex x) ∈ L := Finset.mem_insert_self _ _
  have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {pathEdge y} := by
    ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hs⟩ <;> [simp at hs; rfl]
    · rintro rfl; exact ⟨Or.inr rfl, pathEdge_dim y⟩
  have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty :=
    ⟨pathEdge y, hc1 ▸ Finset.mem_singleton_self _⟩
  have hmin : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 = pathEdge y := by
    have hm : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∈ ({pathEdge y} : Finset (Subcube ℕ)) :=
      hc1 ▸ minCellByG_mem (g := g) h1
    exact Finset.mem_singleton.mp hm
  have hpair : Subcube.vertex (pathVertex x) ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim =
        (Subcube.vertex (pathVertex x)).dim + 1 := by
    rw [hmin]; exact ⟨hle, by rw [pathEdge_dim, Subcube.dim_vertex]⟩
  rw [runLowerStarFinset_of_nonempty g (pathVertex x) L hvx h1 hpair]
  dsimp only
  set used₀ : Finset (Subcube ℕ) := insert (Subcube.vertex (pathVertex x))
    {minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1}
  have hpq1 : readyCofacesIn L used₀ (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, hmin, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [pathEdge_dim])
    · rw [pathEdge_dim] at hdim; omega
  have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
    rw [hmin, hc1, Finset.erase_singleton]
  rw [hpq1, hpq0, runLowerStarLoop_eq_done g L used₀ ∅ ∅ _ ∅
    ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
    Finset.not_nonempty_empty]
  simp only [Finset.coe_singleton]
  congr 1; ext1 <;> [rfl; exact hmin]

private theorem lowerStarPairs_pathComplex_triple {g : (ℕ → Bool) → ℝ} {lo hi x y₁ y₂ : ℕ}
    (hne : y₁ ≠ y₂)
    (hlow : lowerStar (pathComplex lo hi) g (pathVertex x) =
      {Subcube.vertex (pathVertex x), pathEdge y₁, pathEdge y₂})
    (hle₁ : Subcube.vertex (pathVertex x) ≤ pathEdge y₁)
    (hlt : List.Lex (· < ·) (cellSignature g (pathEdge y₁)) (cellSignature g (pathEdge y₂))) :
    lowerStarPairs (pathComplex lo hi) g (pathVertex x) =
      {⟨Subcube.vertex (pathVertex x), pathEdge y₁, hle₁,
        by rw [pathEdge_dim, Subcube.dim_vertex]⟩} := by
  classical
  set L : Finset (Subcube ℕ) := {Subcube.vertex (pathVertex x), pathEdge y₁, pathEdge y₂}
  have hlowL : lowerStar (pathComplex lo hi) g (pathVertex x) = (L : Set (Subcube ℕ)) := by
    simpa [L] using hlow
  rw [lowerStarPairs_eq_of_finset hlowL]
  have hvx : Subcube.vertex (pathVertex x) ∈ L := Finset.mem_insert_self _ _
  have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {pathEdge y₁, pathEdge y₂} := by
    ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hs⟩
      · simp at hs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), pathEdge_dim y₁⟩
      · exact ⟨Or.inr (Or.inr rfl), pathEdge_dim y₂⟩
  have hy₁_mem : pathEdge y₁ ∈ L.filter (fun σ ↦ σ.dim = 1) :=
    hc1 ▸ Finset.mem_insert_self _ _
  have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨pathEdge y₁, hy₁_mem⟩
  have hmin : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 = pathEdge y₁ := by
    have hm : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∈
        ({pathEdge y₁, pathEdge y₂} : Finset (Subcube ℕ)) :=
      hc1 ▸ minCellByG_mem (g := g) h1
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · exfalso
      have h2 := Finset.mem_singleton.mp h
      have hle' := minCellByG_min (g := g) h1 hy₁_mem
      rw [h2] at hle'
      exact lex_irrefl_and_asymm _ _ hlt (hle'.imp id Eq.symm)
  have hpair : Subcube.vertex (pathVertex x) ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim =
        (Subcube.vertex (pathVertex x)).dim + 1 := by
    rw [hmin]; exact ⟨hle₁, by rw [pathEdge_dim, Subcube.dim_vertex]⟩
  rw [runLowerStarFinset_of_nonempty g (pathVertex x) L hvx h1 hpair]
  dsimp only
  set τ₀ := minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1
  set used₀ : Finset (Subcube ℕ) := insert (Subcube.vertex (pathVertex x)) {τ₀}
  have hpq1 : readyCofacesIn L used₀ τ₀ = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [pathEdge_dim])
    · rw [pathEdge_dim] at hdim; omega
    · rw [pathEdge_dim, pathEdge_dim] at hdim; omega
  have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase τ₀ = {pathEdge y₂} := by
    rw [show τ₀ = pathEdge y₁ from hmin, hc1]
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hz, h⟩ ↦ h.resolve_left hz, fun h ↦ ?_⟩
    subst h; exact ⟨pathEdge_injective.ne hne.symm, Or.inr rfl⟩
  rw [hpq1, hpq0]
  have hsub0 : (∅ : Finset (Subcube ℕ)) ⊆ L \ used₀ ∧
      ({pathEdge y₂} : Finset (Subcube ℕ)) ⊆ L \ used₀ := by
    refine ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
    · simp [L]
    · simp only [used₀, τ₀, hmin, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(vertex_pathVertex_ne_pathEdge x y₂).symm, pathEdge_injective.ne hne.symm⟩
  have hpq0ne : ({pathEdge y₂} : Finset (Subcube ℕ)).Nonempty := Finset.singleton_nonempty _
  rw [runLowerStarLoop_eq_step2 g L used₀ ∅ {pathEdge y₂} _ ∅ hsub0
    Finset.not_nonempty_empty hpq0ne]
  have hmin2 : minCellByG g ({pathEdge y₂} : Finset (Subcube ℕ)) hpq0ne = pathEdge y₂ :=
    Finset.mem_singleton.mp (minCellByG_mem (g := g) hpq0ne)
  rw [hmin2, Finset.erase_singleton]
  have hpq1' : readyCofacesIn L (insert (pathEdge y₂) used₀) (pathEdge y₂) = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [pathEdge_dim])
    · rw [pathEdge_dim, pathEdge_dim] at hdim; omega
    · rw [pathEdge_dim] at hdim; omega
  rw [hpq1', runLowerStarLoop_eq_done g L (insert (pathEdge y₂) used₀) ∅ ∅ _ _
    ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
    Finset.not_nonempty_empty]
  simp only [Finset.coe_singleton]
  congr 1; ext1 <;> [rfl; exact hmin]

/-- **Counterexample to the Raw First Formula of `ThmRef{NEJCHCB}` (`arXiv:2111.09295v2`,
lines 655–657 and 683)**: on the genuine 1D cubical path complex `K = pathComplex 0 8` covered by
subcomplexes `U = pathComplex 0 4` and `W = pathComplex 3 8` (`U ⊔ W = K`), with locality radius
`k = 1` and `V K = processLowerStars K g` for a strictly monotone vertex function `g`, the rightmost
boundary pair `p = (v₈ ≤ e₇)` belongs to `V K` and `V(W[1])`, yet is excluded by the raw first
formula `(V(U[1]) ∪ V(W[1])) \ ((V(U[1]) ∪ V(W[1])) \ V(U[3] ⊓ W[3]))` because
`U[3] ⊓ W[3] = pathComplex 0 7` omits vertex `v₈`. -/
theorem not_parallel_merging_first_formula_raw :
    let K : CubicalComplex ℕ := pathComplex 0 8
    let U : CubicalComplex ℕ := pathComplex 0 4
    let W : CubicalComplex ℕ := pathComplex 3 8
    let g : (ℕ → Bool) → ℝ := pathPrefixSum 9
    U ⊔ W = K ∧
    Set.InjOn g K.vertexSet ∧
    processLowerStars K g ≠
      (processLowerStars (cubicalNbhd K U 1) g ∪ processLowerStars (cubicalNbhd K W 1) g) \
        ((processLowerStars (cubicalNbhd K U 1) g ∪ processLowerStars (cubicalNbhd K W 1) g) \
          processLowerStars (cubicalNbhd K U 3 ⊓ cubicalNbhd K W 3) g) := by
  intro K U W g
  refine ⟨pathComplex_sup (by omega) (by omega) (by omega), injOn_pathPrefixSum (by omega), ?_⟩
  let p : CubicalCellPair ℕ :=
    ⟨Subcube.vertex (pathVertex 8), pathEdge 7, pathVertex_le_pathEdge_right 7,
      by rw [pathEdge_dim, Subcube.dim_vertex]⟩
  have hlow_on : ∀ {a b : ℕ}, a ≤ 7 → 8 ≤ b →
      lowerStar (pathComplex a b) g (pathVertex 8) =
        {Subcube.vertex (pathVertex 8), pathEdge 7} := by
    intro a b ha7 hb8
    ext σ
    simp only [mem_lowerStar_iff, CubicalComplex.mem_cells_iff, mem_pathComplex_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(⟨i, hai, hib, rfl⟩ | ⟨i, hai, hib, rfl⟩), h8σ, hmax⟩
      · have h8i : pathVertex 8 = pathVertex i := by simpa using h8σ
        obtain rfl : i = 8 := (pathVertex_injective h8i).symm
        exact Or.inl rfl
      · rcases (mem_verts_pathEdge_iff i (pathVertex 8)).mp h8σ with h | h
        · obtain rfl : i = 8 := (pathVertex_injective h).symm
          have hle := hmax (pathVertex 9) ((mem_verts_pathEdge_iff 8 _).mpr (Or.inr rfl))
          dsimp only [g] at hle
          rw [pathPrefixSum_pathVertex (by omega), pathPrefixSum_pathVertex (by omega)] at hle
          norm_num at hle
        · obtain rfl : i = 7 := by have := pathVertex_injective h; omega
          exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨8, ha7.trans (by omega), hb8, rfl⟩, by simp, fun y hy ↦ by
          have hy8 : y = pathVertex 8 := by simpa using hy
          rw [hy8]⟩
      · refine ⟨Or.inr ⟨7, ha7, by omega, rfl⟩,
          (mem_verts_pathEdge_iff 7 _).mpr (Or.inr rfl), fun y hy ↦ ?_⟩
        rcases (mem_verts_pathEdge_iff 7 y).mp hy with rfl | rfl
        · dsimp only [g]
          rw [pathPrefixSum_pathVertex (by omega), pathPrefixSum_pathVertex (by omega)]
          norm_num
        · exact le_rfl
  have hpK : p ∈ processLowerStars K g := by
    refine mem_processLowerStars_iff.mpr ⟨pathVertex 8,
      mem_vertexSet_pathComplex_iff.mpr ⟨8, by omega, by omega, rfl⟩, ?_⟩
    rw [lowerStarPairs_pathComplex_singleton (hlow_on (by omega) (by omega))]
    exact Set.mem_singleton p
  have hpW1 : p ∈ processLowerStars (cubicalNbhd K W 1) g := by
    rw [cubicalNbhd_pathComplex (by omega) (by omega) (by omega) 1]
    refine mem_processLowerStars_iff.mpr ⟨pathVertex 8,
      mem_vertexSet_pathComplex_iff.mpr ⟨8, by omega, by omega, rfl⟩, ?_⟩
    rw [lowerStarPairs_pathComplex_singleton (hlow_on (by omega) (by omega))]
    exact Set.mem_singleton p
  have hpU3W3 : p ∉ processLowerStars (cubicalNbhd K U 3 ⊓ cubicalNbhd K W 3) g := by
    rw [cubicalNbhd_pathComplex (by omega) (by omega) (by omega) 3,
      cubicalNbhd_pathComplex (by omega) (by omega) (by omega) 3,
      pathComplex_inf, mem_processLowerStars_iff]
    rintro ⟨x, hx, hpx⟩
    have hface := (mem_lowerStar_of_mem_lowerStarPairs hx hpx).1.1
    rw [CubicalComplex.mem_cells_iff, mem_pathComplex_iff] at hface
    rcases hface with ⟨i, _, hi2, hi⟩ | ⟨i, _, _, hi⟩
    · have : 8 = i := pathVertex_injective (Subcube.vertex_injective hi)
      omega
    · exact vertex_pathVertex_ne_pathEdge 8 i hi
  intro heq
  have hp_rhs := heq ▸ hpK
  simp only [Set.mem_sdiff, Set.mem_union] at hp_rhs
  exact hp_rhs.2 ⟨Or.inr hpW1, hpU3W3⟩

/-- **Example (`ExRefName{YIH}`) — Failure of Naive Merging**: on the 4-vertex 1D path complex
`K = pathComplex 0 3` with grayscale values `1, 3, 4, 2` covered by `U = pathComplex 0 2` and
`W = pathComplex 1 3` (`U ⊔ W = K`), the naive merge `V_PLS(U) ∪ V_PLS(W)` strictly differs
from `V_PLS(K)` because the boundary pair `(v₂ ≤ e₁)` belongs to `V_PLS(U)` but not to
`V_PLS(K)`. -/
theorem example_naiveMerge_failure :
    let K : CubicalComplex ℕ := pathComplex 0 3
    let U : CubicalComplex ℕ := pathComplex 0 2
    let W : CubicalComplex ℕ := pathComplex 1 3
    let g : (ℕ → Bool) → ℝ := fun x ↦
      if x 0 = false then 1 else if x 1 = false then 3 else if x 2 = false then 4 else 2
    U ⊔ W = K ∧
    Set.InjOn g K.vertexSet ∧
    processLowerStars K g ≠ processLowerStars U g ∪ processLowerStars W g := by
  intro K U W g
  have hg_val : g (pathVertex 0) = 1 ∧ g (pathVertex 1) = 3 ∧
      g (pathVertex 2) = 4 ∧ g (pathVertex 3) = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [g, pathVertex]
  refine ⟨pathComplex_sup (by omega) (by omega) (by omega), ?_, ?_⟩
  · intro x hx y hy hxy
    rw [mem_vertexSet_pathComplex_iff] at hx hy
    obtain ⟨i, _, hi, rfl⟩ := hx
    obtain ⟨j, _, hj, rfl⟩ := hy
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      first | rfl | linarith [hg_val.1, hg_val.2.1, hg_val.2.2.1, hg_val.2.2.2]
  · let p_err : CubicalCellPair ℕ :=
      ⟨Subcube.vertex (pathVertex 2), pathEdge 1, pathVertex_le_pathEdge_right 1,
        by rw [pathEdge_dim, Subcube.dim_vertex]⟩
    have hlowU : lowerStar U g (pathVertex 2) = {Subcube.vertex (pathVertex 2), pathEdge 1} := by
      ext σ
      simp only [U, mem_lowerStar_iff, CubicalComplex.mem_cells_iff, mem_pathComplex_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(⟨i, hai, hib, rfl⟩ | ⟨i, hai, hib, rfl⟩), h2σ, _⟩
        · have h2i : pathVertex 2 = pathVertex i := by simpa using h2σ
          obtain rfl : i = 2 := (pathVertex_injective h2i).symm
          exact Or.inl rfl
        · rcases (mem_verts_pathEdge_iff i (pathVertex 2)).mp h2σ with h | h
          · obtain rfl : i = 2 := (pathVertex_injective h).symm
            omega
          · obtain rfl : i = 1 := by have := pathVertex_injective h; omega
            exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl ⟨2, by omega, by omega, rfl⟩, by simp, fun y hy ↦ by
            have hy2 : y = pathVertex 2 := by simpa using hy
            rw [hy2]⟩
        · refine ⟨Or.inr ⟨1, by omega, by omega, rfl⟩,
            (mem_verts_pathEdge_iff 1 _).mpr (Or.inr rfl), fun y hy ↦ ?_⟩
          rcases (mem_verts_pathEdge_iff 1 y).mp hy with rfl | rfl
          · linarith [hg_val.2.1, hg_val.2.2.1]
          · exact le_rfl
    have hpU : p_err ∈ processLowerStars U g := by
      refine mem_processLowerStars_iff.mpr ⟨pathVertex 2,
        mem_vertexSet_pathComplex_iff.mpr ⟨2, by omega, by omega, rfl⟩, ?_⟩
      rw [lowerStarPairs_pathComplex_singleton hlowU]
      exact Set.mem_singleton p_err
    have hlowK : lowerStar K g (pathVertex 2) =
        {Subcube.vertex (pathVertex 2), pathEdge 2, pathEdge 1} := by
      ext σ
      simp only [K, mem_lowerStar_iff, CubicalComplex.mem_cells_iff, mem_pathComplex_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(⟨i, hai, hib, rfl⟩ | ⟨i, hai, hib, rfl⟩), h2σ, _⟩
        · have h2i : pathVertex 2 = pathVertex i := by simpa using h2σ
          obtain rfl : i = 2 := (pathVertex_injective h2i).symm
          exact Or.inl rfl
        · rcases (mem_verts_pathEdge_iff i (pathVertex 2)).mp h2σ with h | h
          · obtain rfl : i = 2 := (pathVertex_injective h).symm
            exact Or.inr (Or.inl rfl)
          · obtain rfl : i = 1 := by have := pathVertex_injective h; omega
            exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl ⟨2, by omega, by omega, rfl⟩, by simp, fun y hy ↦ by
            have hy2 : y = pathVertex 2 := by simpa using hy
            rw [hy2]⟩
        · refine ⟨Or.inr ⟨2, by omega, by omega, rfl⟩,
            (mem_verts_pathEdge_iff 2 _).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
          rcases (mem_verts_pathEdge_iff 2 y).mp hy with rfl | rfl
          · exact le_rfl
          · linarith [hg_val.2.2.1, hg_val.2.2.2]
        · refine ⟨Or.inr ⟨1, by omega, by omega, rfl⟩,
            (mem_verts_pathEdge_iff 1 _).mpr (Or.inr rfl), fun y hy ↦ ?_⟩
          rcases (mem_verts_pathEdge_iff 1 y).mp hy with rfl | rfl
          · linarith [hg_val.2.1, hg_val.2.2.1]
          · exact le_rfl
    have hpK_not : p_err ∉ processLowerStars K g := by
      classical
      rw [mem_processLowerStars_iff]
      rintro ⟨x, hxK, hpx⟩
      have hx2 : x = pathVertex 2 := by
        have hlow2 := (mem_lowerStar_of_mem_lowerStarPairs hxK hpx).2
        rw [mem_lowerStar_iff] at hlow2
        have hxmem : x ∈ (pathEdge 1).verts := hlow2.2.1
        rcases (mem_verts_pathEdge_iff 1 x).mp hxmem with rfl | rfl
        · have hle := hlow2.2.2 (pathVertex 2) ((mem_verts_pathEdge_iff 1 _).mpr (Or.inr rfl))
          linarith [hg_val.2.1, hg_val.2.2.1]
        · rfl
      subst hx2
      have hsig_lex : List.Lex (· < ·) (cellSignature g (pathEdge 2))
          (cellSignature g (pathEdge 1)) := by
        have hsig_pair : ∀ (y : ℕ) (u v : ℕ → Bool), u ≠ v → g v < g u →
            (∀ z, z ∈ (pathEdge y).verts ↔ z = u ∨ z = v) →
            cellSignature g (pathEdge y) = [g u, g v] := by
          intro y u v huv hvu hvert
          have hfin := pathEdge_isFiniteDim y
          let instV : Fintype (pathEdge y).verts := (verts_finite_of_isFiniteDim hfin).fintype
          rw [cellSignature_of_isFiniteDim g hfin instV]
          have hv : @Set.toFinset _ (pathEdge y).verts instV = {u, v} := by
            ext z
            rw [@Set.mem_toFinset _ _ instV, hvert]
            simp only [Finset.mem_insert, Finset.mem_singleton]
          set s : Finset ℝ := {g u, g v}
          have himg : (@Set.toFinset _ (pathEdge y).verts instV).image g = s := by
            rw [hv]
            ext r
            simp only [s, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
            · rintro (rfl | rfl)
              · exact ⟨u, Or.inl rfl, rfl⟩
              · exact ⟨v, Or.inr rfl, rfl⟩
          rw [himg]
          have hpair := s.pairwise_sort (· ≥ ·)
          have hnodup : (s.sort (· ≥ ·)).Nodup := s.sort_nodup _
          have hmem : ∀ x, x ∈ s.sort (· ≥ ·) ↔ x = g u ∨ x = g v := fun x ↦ by
            simp only [s, Finset.mem_sort, Finset.mem_insert, Finset.mem_singleton]
          generalize hl : s.sort (· ≥ ·) = l at hpair hnodup hmem
          rcases l with _ | ⟨x, _ | ⟨y', _ | ⟨z, w⟩⟩⟩
          · exact absurd ((hmem (g u)).mpr (Or.inl rfl)) (by simp)
          · have hy' := (hmem (g v)).mpr (Or.inr rfl)
            have hx := (hmem (g u)).mpr (Or.inl rfl)
            simp only [List.mem_singleton] at hy' hx
            linarith
          · have hx := (hmem x).mp (by simp)
            have hy' := (hmem y').mp (by simp)
            simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
            rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl
            · exact absurd rfl hnodup.1.1
            · rfl
            · exfalso
              have hrel : g v ≥ g u := (List.pairwise_cons.mp hpair).1 (g u) (by simp)
              linarith
            · exact absurd rfl hnodup.1.1
          · exfalso
            have hx := (hmem x).mp (by simp)
            have hy := (hmem y').mp (by simp)
            have hz := (hmem z).mp (by simp)
            simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
              tauto
        have h1 : cellSignature g (pathEdge 2) = [4, 2] := by
          rw [← hg_val.2.2.1, ← hg_val.2.2.2]
          exact hsig_pair 2 (pathVertex 2) (pathVertex 3) (pathVertex_injective.ne (by omega))
            (by linarith [hg_val.2.2.1, hg_val.2.2.2]) (mem_verts_pathEdge_iff 2)
        have h2 : cellSignature g (pathEdge 1) = [4, 3] := by
          rw [← hg_val.2.2.1, ← hg_val.2.1]
          exact hsig_pair 1 (pathVertex 2) (pathVertex 1) (pathVertex_injective.ne (by omega))
            (by linarith [hg_val.2.1, hg_val.2.2.1]) fun z ↦
              (mem_verts_pathEdge_iff 1 z).trans or_comm
        rw [h1, h2]
        exact List.Lex.cons (List.Lex.rel (by norm_num))
      rw [lowerStarPairs_pathComplex_triple (by omega : (2 : ℕ) ≠ 1) hlowK
        (pathVertex_le_pathEdge_left 2) hsig_lex, Set.mem_singleton_iff] at hpx
      exact absurd (congrArg CubicalCellPair.coface hpx) (pathEdge_injective.ne (by omega))
    intro heq
    have hpK : p_err ∈ processLowerStars K g := heq ▸ Or.inl hpU
    exact hpK_not hpK

end Counterexamples

end Papers.arxiv_2111_09295
