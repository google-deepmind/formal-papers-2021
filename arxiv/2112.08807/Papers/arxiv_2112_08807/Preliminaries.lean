module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.FamilyG

/-!
# Section 3 Preliminaries: Semidegree Criteria and the 3-Path Dichotomy

This module proves the semidegree and deleted-subtournament `3`-path preliminary lemmas
(`Lemmas 3.1` and `3.2`) of Darbinyan and Gutin (`arXiv:2112.08807v1`,
`main.tex`, L208–293) under standard Lean axioms:

1. **Lemma 3.1 (`lemma_3_1`)**: the six classical tournament semidegree and regularity criteria
   `(i)–(vi)` on canonical `Digraph` carriers, together with explicit `4`-vertex counterexamples
   (`lemma_3_1_v_literal_inDegree_false`, `lemma_3_1_v_literal_outDegree_false`) refuting the
   one-sided statement of `(v)` in the source and establishing the repaired two-sided form.
2. **Lemma 3.2 (`exists_hasDirectedPathOfLength_three_or_isFamilyGPartition`, `lemma_3_2_i`,
   `lemma_3_2_ii`, `lemma_3_2`)**: the sharp threshold `3 * #S + 1 ≤ n` for length-`3`
   `(x, y)`-paths in `T - S` versus membership in the exceptional family $\mathcal{G}$, and the
   length-`4` fallback when `2 * #S ≤ n` and `n ≥ 5`.

## Main declarations

- `Papers.arxiv_2112_08807.lemma_3_1`,
  `Papers.arxiv_2112_08807.lemma_3_1_v_literal_inDegree_false`,
  `Papers.arxiv_2112_08807.lemma_3_1_v_literal_outDegree_false`
- `Papers.arxiv_2112_08807.exists_hasDirectedPathOfLength_three_or_isFamilyGPartition`
- `Papers.arxiv_2112_08807.lemma_3_2_i`, `Papers.arxiv_2112_08807.lemma_3_2_ii`,
  `Papers.arxiv_2112_08807.lemma_3_2`

## Source correspondence

- `main.tex` (Section 3, , , L208–293).

## Formalization Notes

- Lemma 3.1(v) in `main.tex` L226 requires BOTH `d⁻(v) < (p + 1) / 2` AND `d⁺(v) < (p + 1) / 2`;
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Lemma 3.1 and Literal `(v)` Disproofs -/

section Lemma31

/-- Six-part tournament semidegree and regularity characterization: min/max semidegree dichotomies,
degree counts for regular and almost regular tournaments, two-sided `< (p + 1) / 2` almost
regularity criterion, and sharp `< p / 2` regularity criterion. -/
theorem lemma_3_1 {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hp : 2 ≤ Fintype.card V) :
    ((∃ x y : V, x ≠ y ∧ 2 * T.inDegree x ≤ Fintype.card V - 1 ∧
        Fintype.card V - 1 ≤ 2 * T.inDegree y) ∧
     (∃ u v : V, u ≠ v ∧ 2 * T.outDegree u ≤ Fintype.card V - 1 ∧
        Fintype.card V - 1 ≤ 2 * T.outDegree v)) ∧
    (T.IsRegularTournament → ∃ n : ℕ, Fintype.card V = 2 * n + 1 ∧
      ∀ x : V, T.inDegree x = n ∧ T.outDegree x = n) ∧
    (¬ T.IsRegularTournament →
      (∃ x y : V, x ≠ y ∧ 2 * T.inDegree x ≤ Fintype.card V - 2 ∧
        Fintype.card V ≤ 2 * T.inDegree y) ∧
      (∃ u v : V, u ≠ v ∧ 2 * T.outDegree u ≤ Fintype.card V - 2 ∧
        Fintype.card V ≤ 2 * T.outDegree v)) ∧
    (T.IsAlmostRegularTournament → ∃ n : ℕ, 1 ≤ n ∧ Fintype.card V = 2 * n ∧
      (∀ v : V, (T.inDegree v = n ∧ T.outDegree v = n - 1) ∨
        (T.inDegree v = n - 1 ∧ T.outDegree v = n)) ∧
      ({v : V | T.inDegree v = n}.ncard = n ∧
        {v : V | T.outDegree v = n}.ncard = n)) ∧
    (¬ T.IsRegularTournament →
      (∀ v : V, 2 * T.inDegree v < Fintype.card V + 1) →
      (∀ v : V, 2 * T.outDegree v < Fintype.card V + 1) →
      T.IsAlmostRegularTournament) ∧
    (((∀ v : V, 2 * T.inDegree v < Fintype.card V) ∨
      (∀ v : V, 2 * T.outDegree v < Fintype.card V)) → T.IsRegularTournament) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨hT.exists_two_mul_inDegree_le_and_ge hp, hT.exists_two_mul_outDegree_le_and_ge hp⟩,
    fun hreg ↦ hreg.exists_card_eq_two_mul_add_one,
    fun hnreg ↦ ⟨hT.exists_two_mul_inDegree_strict_of_not_regular hnreg,
      hT.exists_two_mul_outDegree_strict_of_not_regular hnreg⟩,
    fun halm ↦ halm.exists_card_eq_two_mul_and_degree_count,
    fun hnreg hin hout ↦
      hT.isAlmostRegularTournament_of_forall_two_mul_lt_card_add_one hnreg hin hout,
    fun h ↦ h.elim hT.isRegularTournament_of_forall_two_mul_inDegree_lt
      hT.isRegularTournament_of_forall_two_mul_outDegree_lt⟩

/-- Explicit `4`-vertex disproof of the one-sided indegree criterion for almost regularity:
`finFourSourceOverCycThree` is a non-regular `4`-vertex tournament with `2 * inDegree v < 5` for
every `v`, yet irregularity `3`. -/
theorem lemma_3_1_v_literal_inDegree_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V),
      T.IsTournament → 2 ≤ Fintype.card V → ¬ T.IsRegularTournament →
      (∀ v : V, 2 * T.inDegree v < Fintype.card V + 1) → T.IsAlmostRegularTournament := by
  intro h
  have halm := h finFourSourceOverCycThree isTournament_finFourSourceOverCycThree
    (by simp) not_isAlmostRegularTournament_finFourSourceOverCycThree.1
    two_mul_inDegree_lt_finFourSourceOverCycThree
  exact not_isAlmostRegularTournament_finFourSourceOverCycThree.2.2 halm

/-- Explicit `4`-vertex disproof of the one-sided outdegree criterion for almost regularity, via
the converse of `finFourSourceOverCycThree`. -/
theorem lemma_3_1_v_literal_outDegree_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V),
      T.IsTournament → 2 ≤ Fintype.card V → ¬ T.IsRegularTournament →
      (∀ v : V, 2 * T.outDegree v < Fintype.card V + 1) → T.IsAlmostRegularTournament := by
  intro h
  have hT_rev : finFourSourceOverCycThree.reverse.IsTournament :=
    isTournament_reverse_iff.mpr isTournament_finFourSourceOverCycThree
  have hnreg_rev : ¬ finFourSourceOverCycThree.reverse.IsRegularTournament := fun hr ↦
    not_isAlmostRegularTournament_finFourSourceOverCycThree.1
      (isRegularTournament_reverse_iff.mp hr)
  have hout_rev : ∀ v : Fin 4,
      2 * finFourSourceOverCycThree.reverse.outDegree v < Fintype.card (Fin 4) + 1 := fun v ↦ by
    simpa [outDegree_reverse] using two_mul_inDegree_lt_finFourSourceOverCycThree v
  have halm_rev := h finFourSourceOverCycThree.reverse hT_rev (by simp) hnreg_rev hout_rev
  exact not_isAlmostRegularTournament_finFourSourceOverCycThree.2.2
    (isAlmostRegularTournament_reverse_iff.mp halm_rev)

end Lemma31

/-! ### Section 2: Lemma 3.2 -/

section Lemma32
variable {V : Type*}

private lemma isRegularOn_of_induce [Fintype V] {T : Digraph V} {U : Finset V}
    {inst : Fintype (U : Set V)}
    (h : @IsRegularTournament (U : Set V) inst (T.induce (U : Set V))) :
    IsRegularOn T (U : Set V) := by
  classical
  rw [isRegularOn_iff]
  convert h

private lemma not_hasDirectedPathOfLength_three_common [Fintype V] [DecidableEq V]
    {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    {S : Finset V} {x y : V} (hne : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S)
    (hno3 : ¬ (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3) :
    let A₀ : Finset V := Finset.univ \ (insert x (insert y S));
    let Px : Finset V := outNeighborFinset T x A₀;
    let Py : Finset V := inNeighborFinset T y A₀;
    let R : Finset V := Px ∩ Py;
    #R ≤ 1 ∧ n - #S - 1 ≤ #Px ∧ n - #S - 1 ≤ #Py ∧
      n - #S - 2 ≤ #(Px \ R) ∧ n - #S - 2 ≤ #(Py \ R) ∧
      (∀ c ∈ Py, ∀ a ∈ Px, c ≠ a → T.Adj c a) := by
  classical
  intro A₀ Px Py R
  have hT := hreg.isTournament
  have hdom_ca : ∀ c ∈ Py, ∀ a ∈ Px, c ≠ a → T.Adj c a := by
    intro c hc a ha hca
    refine (hT.adj_iff_not_adj hca).mpr fun hac ↦ hno3 ?_
    obtain ⟨hcA, hcy⟩ := mem_inNeighborFinset.mp hc
    obtain ⟨haA, hxa⟩ := mem_outNeighborFinset.mp ha
    have haS : a ∉ (S : Set V) := fun h ↦ by
      have haS' : a ∈ S := Finset.mem_coe.mp h
      simp [A₀, haS'] at haA
    have hcS : c ∉ (S : Set V) := fun h ↦ by
      have hcS' : c ∈ S := Finset.mem_coe.mp h
      simp [A₀, hcS'] at hcA
    have hax : a ≠ x := fun h ↦ by simp [A₀, h] at haA
    have hay : a ≠ y := fun h ↦ by simp [A₀, h] at haA
    have hcx : c ≠ x := fun h ↦ by simp [A₀, h] at hcA
    have hcy' : c ≠ y := fun h ↦ by simp [A₀, h] at hcA
    let Q : List {w : V // w ∈ (S : Set V)ᶜ} :=
      [⟨x, hxS⟩, ⟨a, haS⟩, ⟨c, hcS⟩, ⟨y, hyS⟩]
    refine ⟨Q, ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩, rfl⟩
    · simp [Q, hax.symm, hcx.symm, hne, hca.symm, hay, hcy']
    · simp only [Q, List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true]
      exact ⟨hxa, hac, hcy⟩
  have hR_le : #R ≤ 1 := by
    by_contra hgt
    have h2 : 1 < #R := by omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hr₁x, hr₁y⟩ := mem_inter.mp hr₁
    obtain ⟨hr₂x, hr₂y⟩ := mem_inter.mp hr₂
    rcases hT.adj_or_adj hrne with h12 | h21
    · exact (hT.isOriented.not_adj_symm h12) (hdom_ca r₂ hr₂y r₁ hr₁x hrne.symm)
    · exact (hT.isOriented.not_adj_symm h21) (hdom_ca r₁ hr₁y r₂ hr₂x hrne)
  have hPx_ge : n - #S - 1 ≤ #Px := by
    have hx_sub : outNeighborFinset T x (Finset.univ \ S) ⊆ Px ∪ {y} := by
      intro w hw
      obtain ⟨hwS, hxw⟩ := mem_outNeighborFinset.mp hw
      rw [mem_sdiff] at hwS
      by_cases hwy : w = y
      · exact mem_union.mpr (.inr (mem_singleton.mpr hwy))
      · have hwx : w ≠ x := (hT.isLoopless.ne_of_adj hxw).symm
        exact mem_union.mpr (.inl (mem_outNeighborFinset.mpr
          ⟨by simp [A₀, hwS.2, hwx, hwy], hxw⟩))
    have hc := (Finset.card_le_card hx_sub).trans (Finset.card_union_le _ _)
    have hl := sub_card_le_outNeighborFinset_sdiff hreg hcard (S := S) x
    simp only [Finset.card_singleton] at hc
    omega
  have hPy_ge : n - #S - 1 ≤ #Py := by
    have hy_sub : inNeighborFinset T y (Finset.univ \ S) ⊆ Py ∪ {x} := by
      intro w hw
      obtain ⟨hwS, hwy⟩ := mem_inNeighborFinset.mp hw
      rw [mem_sdiff] at hwS
      by_cases hwx : w = x
      · exact mem_union.mpr (.inr (mem_singleton.mpr hwx))
      · have hwy' : w ≠ y := hT.isLoopless.ne_of_adj hwy
        exact mem_union.mpr (.inl (mem_inNeighborFinset.mpr
          ⟨by simp [A₀, hwS.2, hwx, hwy'], hwy⟩))
    have hc := (Finset.card_le_card hy_sub).trans (Finset.card_union_le _ _)
    have hl := sub_card_le_inNeighborFinset_sdiff hreg hcard (S := S) y
    simp only [Finset.card_singleton] at hc
    omega
  have hsdiff_x : #(Px \ R) = #Px - #R := Finset.card_sdiff_of_subset Finset.inter_subset_left
  have hsdiff_y : #(Py \ R) = #Py - #R := Finset.card_sdiff_of_subset Finset.inter_subset_right
  refine ⟨hR_le, hPx_ge, hPy_ge, by omega, by omega, hdom_ca⟩

/-- Anchored `3`-path dichotomy in a regular tournament of order `2n + 1` (`n ≥ 3`): for `x ≠ y`
outside `S` with `3 * #S + 1 ≤ n`, either `T - S` has a directed `(x, y)`-path of length `3`, or
`T` admits a canonical `IsFamilyGPartition` anchored at `x` and `y` with `S` as the deleted set
(forcing `T.Adj x y` and `n = 3 * #S + 1`). -/
theorem exists_hasDirectedPathOfLength_three_or_isFamilyGPartition
    [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hn : 3 ≤ n) {S : Finset V} (hS : 3 * #S + 1 ≤ n)
    {x y : V} (hne : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) :
    (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 ∨
      ∃ z A B C, IsFamilyGPartition T #S x y z A B C S := by
  classical
  by_cases hpath : (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3
  · exact .inl hpath
  refine .inr ?_
  have hT := hreg.isTournament
  have hx0 : Nonempty V := ⟨x⟩
  have hdeg_all : ∀ w : V, T.inDegree w = n ∧ T.outDegree w = n := by
    intro w
    obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
    have : n' = n := by omega
    subst this; exact hd' w
  obtain ⟨hR_le, hPx_ge, hPy_ge, hAG_ge, hCG_ge, hdom_ca⟩ :=
    not_hasDirectedPathOfLength_three_common hreg hcard hne hxS hyS hpath
  set k : ℕ := #S with hk_def
  set A₀ : Finset V := Finset.univ \ (insert x (insert y S)) with hA₀_def
  set Px : Finset V := outNeighborFinset T x A₀ with hPx_def
  set Py : Finset V := inNeighborFinset T y A₀ with hPy_def
  set R : Finset V := Px ∩ Py with hR_def
  set AG : Finset V := Px \ R with hAG_def
  set CG : Finset V := Py \ R with hCG_def
  set BG : Finset V := A₀ \ (Px ∪ Py) with hBG_def
  have hAG_card_eq : #AG + #R = #Px := by
    have hsub : R ⊆ Px := Finset.inter_subset_left
    have hle : #R ≤ #Px := Finset.card_le_card hsub
    have hs := Finset.card_sdiff_of_subset hsub
    rw [← hAG_def] at hs
    omega
  have hCG_card_eq : #CG + #R = #Py := by
    have hsub : R ⊆ Py := Finset.inter_subset_right
    have hle : #R ≤ #Py := Finset.card_le_card hsub
    have hs := Finset.card_sdiff_of_subset hsub
    rw [← hCG_def] at hs
    omega
  have hAG_ne : AG.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huAG, hu_in⟩ := exists_two_mul_inDegreeIn_ge hT hAG_ne
  have huA₀ : u ∈ A₀ := (Finset.sdiff_subset.trans (outNeighborFinset_subset T x A₀)) huAG
  have hu_mem : u ∈ Px ∧ u ∉ Py := by
    have := mem_sdiff.mp huAG
    refine ⟨this.1, fun h ↦ this.2 (mem_inter.mpr ⟨this.1, h⟩)⟩
  have hux : T.Adj x u := (mem_outNeighborFinset.mp hu_mem.1).2
  have huy : T.Adj y u := by
    have hne_uy : u ≠ y := fun h ↦ by simp [A₀, h] at huA₀
    refine (hT.adj_iff_not_adj hne_uy.symm).mpr fun hu_y ↦ hu_mem.2 ?_
    exact mem_inNeighborFinset.mpr ⟨huA₀, hu_y⟩
  have hdom_Py_u : ∀ c ∈ Py, T.Adj c u := fun c hc ↦
    hdom_ca c hc u hu_mem.1 fun hcu ↦ hu_mem.2 (hcu ▸ hc)
  have hdisj_pair : Disjoint ({x, y} : Finset V) Py := by
    rw [Finset.disjoint_left]
    intro w hw hPy
    have hwA₀ := (inNeighborFinset_subset T y A₀) hPy
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [A₀] at hwA₀
  have hdisj_AG_Py : Disjoint ({x, y} ∪ Py) (inNeighborFinset T u AG) := by
    rw [Finset.disjoint_left]
    intro w hw hwAG
    have hwA : w ∈ AG := (inNeighborFinset_subset T u AG) hwAG
    have hwA₀ := (Finset.sdiff_subset.trans (outNeighborFinset_subset T x A₀)) hwA
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (rfl | rfl) | hwPy
    · simp [A₀] at hwA₀
    · simp [A₀] at hwA₀
    · exact (mem_sdiff.mp hwA).2 (mem_inter.mpr ⟨(mem_sdiff.mp hwA).1, hwPy⟩)
  have hu_in_card : 2 + #Py + #(inNeighborFinset T u AG) ≤ T.inDegree u := by
    have hsub2 : ({x, y} ∪ Py ∪ inNeighborFinset T u AG) ⊆ inNeighborFinset T u Finset.univ := by
      intro w hw
      refine mem_inNeighborFinset.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with ((rfl | rfl) | hw) | hw
      · exact hux
      · exact huy
      · exact hdom_Py_u w hw
      · exact (mem_inNeighborFinset.mp hw).2
    have hc_le := Finset.card_le_card hsub2
    rw [Finset.card_union_of_disjoint hdisj_AG_Py, Finset.card_union_of_disjoint hdisj_pair,
      Finset.card_pair hne, card_inNeighborFinset_univ T] at hc_le
    exact hc_le
  have hu_deg : T.inDegree u = n := (hdeg_all u).1
  have hn_eq : n = 3 * k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hR_eq : #R = 1 := by omega
  have hPx_eq : #Px = 2 * k := by omega
  have hPy_eq : #Py = 2 * k := by omega
  have hAG_eq : #AG = 2 * k - 1 := by omega
  have hCG_eq : #CG = 2 * k - 1 := by omega
  obtain ⟨z, hzR_eq⟩ := Finset.card_eq_one.mp hR_eq
  have hzR : z ∈ R := by rw [hzR_eq]; exact Finset.mem_singleton_self z
  have hzPx : z ∈ Px := (Finset.mem_inter.mp (by rwa [hR_def] at hzR)).1
  have hzPy : z ∈ Py := (Finset.mem_inter.mp (by rwa [hR_def] at hzR)).2
  have hzA₀ : z ∈ A₀ := (outNeighborFinset_subset T x A₀) hzPx
  have hxz : T.Adj x z := (mem_outNeighborFinset.mp hzPx).2
  have hzy : T.Adj z y := (mem_inNeighborFinset.mp hzPy).2
  have hz_not_AG : z ∉ AG := fun h ↦ (mem_sdiff.mp h).2 hzR
  have hz_not_CG : z ∉ CG := fun h ↦ (mem_sdiff.mp h).2 hzR
  have hAG_sub_A₀ : AG ⊆ A₀ := Finset.sdiff_subset.trans (outNeighborFinset_subset T x A₀)
  have hCG_sub_A₀ : CG ⊆ A₀ := Finset.sdiff_subset.trans (inNeighborFinset_subset T y A₀)
  have hBG_sub_A₀ : BG ⊆ A₀ := Finset.sdiff_subset
  have hz_ne_x : x ≠ z := fun h ↦ by simp [A₀, h.symm] at hzA₀
  have hz_ne_y : y ≠ z := fun h ↦ by simp [A₀, h.symm] at hzA₀
  have hcard_yS : #(insert y S) = k + 1 := Finset.card_insert_of_notMem hyS
  have hcard_xS : #(insert x S) = k + 1 := Finset.card_insert_of_notMem hxS
  have hA₀_card : #A₀ = 5 * k + 1 := by
    have hcard_ins : #(insert x (insert y S)) = k + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hxS]), hcard_yS]
    rw [hA₀_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      hcard_ins]
    omega
  have hPxPy_card : #(Px ∪ Py) = 4 * k - 1 := by
    have hu := Finset.card_union_add_card_inter Px Py
    rw [← hR_def] at hu
    omega
  have hBG_card : #BG = k + 2 := by
    have hsub_u : Px ∪ Py ⊆ A₀ :=
      Finset.union_subset (outNeighborFinset_subset T x A₀) (inNeighborFinset_subset T y A₀)
    have hbd := Finset.card_sdiff_of_subset hsub_u
    rw [← hBG_def] at hbd
    omega
  have hPx_disj_yS : Disjoint Px (insert y S) := by
    rw [Finset.disjoint_left]
    intro w hwPx hwyS
    have hwA₀ := (outNeighborFinset_subset T x A₀) hwPx
    simp only [A₀, mem_sdiff, mem_univ, mem_insert, true_and, not_or] at hwA₀
    simp only [mem_insert] at hwyS
    rcases hwyS with rfl | hwS
    · exact hwA₀.2.1 rfl
    · exact hwA₀.2.2 hwS
  have hxOut_eq : outNeighborFinset T x Finset.univ = Px ∪ insert y S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨_, hxw⟩ := mem_outNeighborFinset.mp hw
      have hwx : w ≠ x := (hT.isLoopless.ne_of_adj hxw).symm
      by_cases hwyS : w ∈ insert y S
      · exact mem_union.mpr (.inr hwyS)
      · exact mem_union.mpr (.inl (mem_outNeighborFinset.mpr
          ⟨by simp [A₀, hwx, show w ≠ y by simp_all, show w ∉ S by simp_all], hxw⟩))
    · rw [card_outNeighborFinset_univ T, Finset.card_union_of_disjoint hPx_disj_yS, hPx_eq,
        hcard_yS, (hdeg_all x).2, hn_eq]
      omega
  have hxy : T.Adj x y := by
    have hy_mem : y ∈ outNeighborFinset T x Finset.univ :=
      hxOut_eq ▸ mem_union.mpr (.inr (mem_insert_self y S))
    exact (mem_outNeighborFinset.mp hy_mem).2
  have hxS_dom : ∀ s ∈ S, T.Adj x s := fun s hs ↦ by
    have hs_mem : s ∈ outNeighborFinset T x Finset.univ :=
      hxOut_eq ▸ mem_union.mpr (.inr (mem_insert_of_mem hs))
    exact (mem_outNeighborFinset.mp hs_mem).2
  have hPy_disj_xS : Disjoint Py (insert x S) := by
    rw [Finset.disjoint_left]
    intro w hwPy hwxS
    have hwA₀ := (inNeighborFinset_subset T y A₀) hwPy
    simp only [A₀, mem_sdiff, mem_univ, mem_insert, true_and, not_or] at hwA₀
    simp only [mem_insert] at hwxS
    rcases hwxS with rfl | hwS
    · exact hwA₀.1 rfl
    · exact hwA₀.2.2 hwS
  have hyIn_eq : inNeighborFinset T y Finset.univ = Py ∪ insert x S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨_, hwy⟩ := mem_inNeighborFinset.mp hw
      have hwy' : w ≠ y := hT.isLoopless.ne_of_adj hwy
      by_cases hwxS : w ∈ insert x S
      · exact mem_union.mpr (.inr hwxS)
      · exact mem_union.mpr (.inl (mem_inNeighborFinset.mpr
          ⟨by simp [A₀, hwy', show w ≠ x by simp_all, show w ∉ S by simp_all], hwy⟩))
    · rw [card_inNeighborFinset_univ T, Finset.card_union_of_disjoint hPy_disj_xS, hPy_eq,
        hcard_xS, (hdeg_all y).1, hn_eq]
      omega
  have hSy_dom : ∀ s ∈ S, T.Adj s y := fun s hs ↦ by
    have hs_mem : s ∈ inNeighborFinset T y Finset.univ :=
      hyIn_eq ▸ mem_union.mpr (.inr (mem_insert_of_mem hs))
    exact (mem_inNeighborFinset.mp hs_mem).2
  have hyAG : ∀ a ∈ AG, T.Adj y a := fun a ha ↦ by
    have haA₀ := hAG_sub_A₀ ha
    have hay : y ≠ a := fun h ↦ by simp [A₀, h] at haA₀
    refine (hT.adj_iff_not_adj hay).mpr fun hay_in ↦ (mem_sdiff.mp ha).2 ?_
    exact mem_inter.mpr ⟨(mem_sdiff.mp ha).1, mem_inNeighborFinset.mpr ⟨haA₀, hay_in⟩⟩
  have hCGx : ∀ c ∈ CG, T.Adj c x := fun c hc ↦ by
    have hcA₀ := hCG_sub_A₀ hc
    have hcx : c ≠ x := fun h ↦ by simp [A₀, h] at hcA₀
    refine (hT.adj_iff_not_adj hcx).mpr fun hxc_out ↦ (mem_sdiff.mp hc).2 ?_
    exact mem_inter.mpr ⟨mem_outNeighborFinset.mpr ⟨hcA₀, hxc_out⟩, (mem_sdiff.mp hc).1⟩
  have hyBG : ∀ b ∈ BG, T.Adj y b := fun b hb ↦ by
    have hbA₀ := hBG_sub_A₀ hb
    have hby : y ≠ b := fun h ↦ by simp [A₀, h] at hbA₀
    refine (hT.adj_iff_not_adj hby).mpr fun hby_in ↦ (mem_sdiff.mp hb).2 ?_
    exact mem_union.mpr (.inr (mem_inNeighborFinset.mpr ⟨hbA₀, hby_in⟩))
  have hBGx : ∀ b ∈ BG, T.Adj b x := fun b hb ↦ by
    have hbA₀ := hBG_sub_A₀ hb
    have hbx : b ≠ x := fun h ↦ by simp [A₀, h] at hbA₀
    refine (hT.adj_iff_not_adj hbx).mpr fun hxb_out ↦ (mem_sdiff.mp hb).2 ?_
    exact mem_union.mpr (.inl (mem_outNeighborFinset.mpr ⟨hbA₀, hxb_out⟩))
  have hAG_reg : (T.induce (AG : Set V)).IsRegularTournament := by
    refine regular_induce_finset_of_forall_two_mul_lt hT fun a ha ↦ ?_
    have ha_Px : a ∈ Px := (mem_sdiff.mp ha).1
    have ha_notPy : a ∉ Py := fun h ↦ (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨ha_Px, h⟩)
    have hsub_a : ({x, y} ∪ Py ∪ inNeighborFinset T a AG) ⊆ inNeighborFinset T a Finset.univ := by
      intro w hw
      refine mem_inNeighborFinset.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with ((rfl | rfl) | hw) | hw
      · exact (mem_outNeighborFinset.mp ha_Px).2
      · exact hyAG a ha
      · exact hdom_ca w hw a ha_Px fun heq ↦ ha_notPy (heq ▸ hw)
      · exact (mem_inNeighborFinset.mp hw).2
    have hdisj_a : Disjoint ({x, y} ∪ Py) (inNeighborFinset T a AG) := by
      rw [Finset.disjoint_left]
      intro w hw hwAG
      have hwA := (inNeighborFinset_subset T a AG) hwAG
      have hwA₀ := hAG_sub_A₀ hwA
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with (rfl | rfl) | hwPy
      · simp [A₀] at hwA₀
      · simp [A₀] at hwA₀
      · exact (mem_sdiff.mp hwA).2 (mem_inter.mpr ⟨(mem_sdiff.mp hwA).1, hwPy⟩)
    have hc_le := Finset.card_le_card hsub_a
    rw [Finset.card_union_of_disjoint hdisj_a, Finset.card_union_of_disjoint hdisj_pair,
      Finset.card_pair hne, card_inNeighborFinset_univ T, (hdeg_all a).1, hn_eq] at hc_le
    omega
  have hCG_reg : (T.induce (CG : Set V)).IsRegularTournament := by
    rw [← isRegularTournament_reverse_iff, reverse_induce]
    refine regular_induce_finset_of_forall_two_mul_lt (isTournament_reverse_iff.mpr hT)
      fun c hc ↦ ?_
    rw [inNeighborFinset_reverse]
    have hc_Py : c ∈ Py := (mem_sdiff.mp hc).1
    have hc_notPx : c ∉ Px := fun h ↦ (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨h, hc_Py⟩)
    have hdisj_xyPx : Disjoint ({x, y} : Finset V) Px := by
      rw [Finset.disjoint_left]
      intro w hw hwPx
      have hwA₀ := (outNeighborFinset_subset T x A₀) hwPx
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [A₀] at hwA₀
    have hdisj_c : Disjoint ({x, y} ∪ Px) (outNeighborFinset T c CG) := by
      rw [Finset.disjoint_left]
      intro w hw hwCG
      have hwC := (outNeighborFinset_subset T c CG) hwCG
      have hwA₀ := hCG_sub_A₀ hwC
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with (rfl | rfl) | hwPx
      · simp [A₀] at hwA₀
      · simp [A₀] at hwA₀
      · exact (mem_sdiff.mp hwC).2 (mem_inter.mpr ⟨hwPx, (mem_sdiff.mp hwC).1⟩)
    have hsub_c :
        ({x, y} ∪ Px ∪ outNeighborFinset T c CG) ⊆ outNeighborFinset T c Finset.univ := by
      intro w hw
      refine mem_outNeighborFinset.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with ((rfl | rfl) | hw) | hw
      · exact hCGx c hc
      · exact (mem_inNeighborFinset.mp hc_Py).2
      · exact hdom_ca c hc_Py w hw fun heq ↦ hc_notPx (heq.symm ▸ hw)
      · exact (mem_outNeighborFinset.mp hw).2
    have hc_le := Finset.card_le_card hsub_c
    rw [Finset.card_union_of_disjoint hdisj_c, Finset.card_union_of_disjoint hdisj_xyPx,
      Finset.card_pair hne, card_outNeighborFinset_univ T, (hdeg_all c).2, hn_eq] at hc_le
    omega
  have ha_in_exact :
      ∀ a ∈ AG, inNeighborFinset T a Finset.univ = {x, y} ∪ Py ∪ inNeighborFinset T a AG := by
    intro a ha
    have ha_Px : a ∈ Px := (mem_sdiff.mp ha).1
    have ha_notPy : a ∉ Py := fun h ↦ (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨ha_Px, h⟩)
    have hdisj_a : Disjoint ({x, y} ∪ Py) (inNeighborFinset T a AG) := by
      rw [Finset.disjoint_left]
      intro w hw hwAG
      have hwA := (inNeighborFinset_subset T a AG) hwAG
      have hwA₀ := hAG_sub_A₀ hwA
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with (rfl | rfl) | hwPy
      · simp [A₀] at hwA₀
      · simp [A₀] at hwA₀
      · exact (mem_sdiff.mp hwA).2 (mem_inter.mpr ⟨(mem_sdiff.mp hwA).1, hwPy⟩)
    have hsub_a :
        ({x, y} ∪ Py ∪ inNeighborFinset T a AG) ⊆ inNeighborFinset T a Finset.univ := by
      intro w hw
      refine mem_inNeighborFinset.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with ((rfl | rfl) | hw) | hw
      · exact (mem_outNeighborFinset.mp ha_Px).2
      · exact hyAG a ha
      · exact hdom_ca w hw a ha_Px fun heq ↦ ha_notPy (heq ▸ hw)
      · exact (mem_inNeighborFinset.mp hw).2
    have hdeg_in := (regular_induce_finset_degree hAG_ne hAG_reg).2 a ha
    have hca : #(inNeighborFinset T a AG) = k - 1 := by omega
    refine (Finset.eq_of_subset_of_card_le hsub_a ?_).symm
    rw [card_inNeighborFinset_univ T, Finset.card_union_of_disjoint hdisj_a,
      Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hne, hPy_eq, hca,
      (hdeg_all a).1, hn_eq]
    omega
  have hCG_ne : CG.Nonempty := Finset.card_pos.mp (by omega)
  have hc_out_exact :
      ∀ c ∈ CG, outNeighborFinset T c Finset.univ = {x, y} ∪ Px ∪ outNeighborFinset T c CG := by
    intro c hc
    have hc_Py : c ∈ Py := (mem_sdiff.mp hc).1
    have hc_notPx : c ∉ Px := fun h ↦ (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨h, hc_Py⟩)
    have hdisj_xyPx : Disjoint ({x, y} : Finset V) Px := by
      rw [Finset.disjoint_left]
      intro w hw hwPx
      have hwA₀ := (outNeighborFinset_subset T x A₀) hwPx
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [A₀] at hwA₀
    have hdisj_c : Disjoint ({x, y} ∪ Px) (outNeighborFinset T c CG) := by
      rw [Finset.disjoint_left]
      intro w hw hwCG
      have hwC := (outNeighborFinset_subset T c CG) hwCG
      have hwA₀ := hCG_sub_A₀ hwC
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with (rfl | rfl) | hwPx
      · simp [A₀] at hwA₀
      · simp [A₀] at hwA₀
      · exact (mem_sdiff.mp hwC).2 (mem_inter.mpr ⟨hwPx, (mem_sdiff.mp hwC).1⟩)
    have hsub_c :
        ({x, y} ∪ Px ∪ outNeighborFinset T c CG) ⊆ outNeighborFinset T c Finset.univ := by
      intro w hw
      refine mem_outNeighborFinset.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_union, mem_insert, mem_singleton] at hw
      rcases hw with ((rfl | rfl) | hw) | hw
      · exact hCGx c hc
      · exact (mem_inNeighborFinset.mp hc_Py).2
      · exact hdom_ca c hc_Py w hw fun heq ↦ hc_notPx (heq.symm ▸ hw)
      · exact (mem_outNeighborFinset.mp hw).2
    have hdeg_out := (regular_induce_finset_degree hCG_ne hCG_reg).2 c hc
    have hcc : #(outNeighborFinset T c CG) = k - 1 := by omega
    refine (Finset.eq_of_subset_of_card_le hsub_c ?_).symm
    rw [card_outNeighborFinset_univ T, Finset.card_union_of_disjoint hdisj_c,
      Finset.card_union_of_disjoint hdisj_xyPx, Finset.card_pair hne, hPx_eq, hcc,
      (hdeg_all c).2, hn_eq]
    omega
  have hAG_dom_BG : DominatesSet T AG BG := by
    rw [dominatesSet_iff]
    intro a ha b hb
    have hbA₀ := hBG_sub_A₀ hb
    have hab : a ≠ b :=
      fun h ↦ (mem_sdiff.mp hb).2 (mem_union.mpr (.inl (h ▸ (mem_sdiff.mp ha).1)))
    refine (hT.adj_iff_not_adj hab).mpr fun hba ↦ ?_
    have hb_mem : b ∈ inNeighborFinset T a Finset.univ :=
      mem_inNeighborFinset.mpr ⟨mem_univ b, hba⟩
    rw [ha_in_exact a ha] at hb_mem
    simp only [mem_union, mem_insert, mem_singleton] at hb_mem
    rcases hb_mem with ((rfl | rfl) | hbPy) | hbAG
    · simp [A₀] at hbA₀
    · simp [A₀] at hbA₀
    · exact (mem_sdiff.mp hb).2 (mem_union.mpr (.inr hbPy))
    · have hb_in := (inNeighborFinset_subset T a AG) hbAG
      exact (mem_sdiff.mp hb).2 (mem_union.mpr (.inl (mem_sdiff.mp hb_in).1))
  have hAG_dom_S : DominatesSet T AG S := by
    rw [dominatesSet_iff]
    intro a ha s hs
    have has : a ≠ s := fun h ↦ by
      have := hAG_sub_A₀ ha; simp [A₀, h, hs] at this
    refine (hT.adj_iff_not_adj has).mpr fun hsa ↦ ?_
    have hs_mem : s ∈ inNeighborFinset T a Finset.univ :=
      mem_inNeighborFinset.mpr ⟨mem_univ s, hsa⟩
    rw [ha_in_exact a ha] at hs_mem
    simp only [mem_union, mem_insert, mem_singleton] at hs_mem
    rcases hs_mem with ((rfl | rfl) | hsPy) | hsAG
    · contradiction
    · contradiction
    · have := (inNeighborFinset_subset T y A₀) hsPy; simp [A₀, hs] at this
    · have := hAG_sub_A₀ ((inNeighborFinset_subset T a AG) hsAG); simp [A₀, hs] at this
  have hBG_dom_CG : DominatesSet T BG CG := by
    rw [dominatesSet_iff]
    intro b hb c hc
    have hbA₀ := hBG_sub_A₀ hb
    have hbc : b ≠ c :=
      fun h ↦ (mem_sdiff.mp hb).2 (mem_union.mpr (.inr (h ▸ (mem_sdiff.mp hc).1)))
    refine (hT.adj_iff_not_adj hbc).mpr fun hcb ↦ ?_
    have hb_mem : b ∈ outNeighborFinset T c Finset.univ :=
      mem_outNeighborFinset.mpr ⟨mem_univ b, hcb⟩
    rw [hc_out_exact c hc] at hb_mem
    simp only [mem_union, mem_insert, mem_singleton] at hb_mem
    rcases hb_mem with ((rfl | rfl) | hbPx) | hbCG
    · simp [A₀] at hbA₀
    · simp [A₀] at hbA₀
    · exact (mem_sdiff.mp hb).2 (mem_union.mpr (.inl hbPx))
    · have hb_in := (outNeighborFinset_subset T c CG) hbCG
      exact (mem_sdiff.mp hb).2 (mem_union.mpr (.inr (mem_sdiff.mp hb_in).1))
  have hS_dom_CG : DominatesSet T S CG := by
    rw [dominatesSet_iff]
    intro s hs c hc
    have hsc : s ≠ c := fun h ↦ by
      have := hCG_sub_A₀ hc; simp [A₀, h.symm, hs] at this
    refine (hT.adj_iff_not_adj hsc).mpr fun hcs ↦ ?_
    have hs_mem : s ∈ outNeighborFinset T c Finset.univ :=
      mem_outNeighborFinset.mpr ⟨mem_univ s, hcs⟩
    rw [hc_out_exact c hc] at hs_mem
    simp only [mem_union, mem_insert, mem_singleton] at hs_mem
    rcases hs_mem with ((rfl | rfl) | hsPx) | hsCG
    · contradiction
    · contradiction
    · have := (outNeighborFinset_subset T x A₀) hsPx; simp [A₀, hs] at this
    · have := hCG_sub_A₀ ((outNeighborFinset_subset T c CG) hsCG); simp [A₀, hs] at this
  have hCG_dom_AG : DominatesSet T CG AG := dominatesSet_iff.mpr fun c hc a ha ↦
    hdom_ca c (mem_sdiff.mp hc).1 a (mem_sdiff.mp ha).1 fun hca ↦ hz_not_AG (by
      have hcR : c ∈ R := mem_inter.mpr ⟨hca ▸ (mem_sdiff.mp ha).1, (mem_sdiff.mp hc).1⟩
      rw [hzR_eq, mem_singleton] at hcR
      exact hcR ▸ hca ▸ ha)
  have hCG_dom_z : ∀ c ∈ CG, T.Adj c z := fun c hc ↦
    hdom_ca c (mem_sdiff.mp hc).1 z hzPx fun hcz ↦ hz_not_CG (hcz ▸ hc)
  have hz_dom_AG : ∀ a ∈ AG, T.Adj z a := fun a ha ↦
    hdom_ca z hzPy a (mem_sdiff.mp ha).1 fun hza ↦ hz_not_AG (hza ▸ ha)
  have hz_not_BG : z ∉ BG := fun h ↦ (mem_sdiff.mp h).2 (mem_union.mpr (.inl hzPx))
  have hz_not_S : z ∉ S := fun h ↦ by simp [A₀, h] at hzA₀
  have hdisj_AG_BG : Disjoint AG BG := Finset.disjoint_left.mpr fun w hwA hwB ↦
    (mem_sdiff.mp hwB).2 (mem_union.mpr (.inl (mem_sdiff.mp hwA).1))
  have hdisj_AG_CG : Disjoint AG CG := Finset.disjoint_left.mpr fun w hwA hwC ↦
    (mem_sdiff.mp hwA).2 (mem_inter.mpr ⟨(mem_sdiff.mp hwA).1, (mem_sdiff.mp hwC).1⟩)
  have hdisj_AG_S : Disjoint AG S := Finset.disjoint_left.mpr fun w hwA hwS ↦ by
    have := hAG_sub_A₀ hwA; simp [A₀, hwS] at this
  have hdisj_BG_CG : Disjoint BG CG := Finset.disjoint_left.mpr fun w hwB hwC ↦
    (mem_sdiff.mp hwB).2 (mem_union.mpr (.inr (mem_sdiff.mp hwC).1))
  have hdisj_BG_S : Disjoint BG S := Finset.disjoint_left.mpr fun w hwB hwS ↦ by
    have := hBG_sub_A₀ hwB; simp [A₀, hwS] at this
  have hdisj_CG_S : Disjoint CG S := Finset.disjoint_left.mpr fun w hwC hwS ↦ by
    have := hCG_sub_A₀ hwC; simp [A₀, hwS] at this
  set ZBS : Finset V := insert z (BG ∪ S) with hZBS_def
  have hZBS_card : #ZBS = 2 * k + 3 := by
    rw [hZBS_def, Finset.card_insert_of_notMem (by simp [hz_not_BG, hz_not_S]),
      Finset.card_union_of_disjoint hdisj_BG_S, hBG_card]
    omega
  have hZBS_set : (ZBS : Set V) = {w : V | w = z ∨ w ∈ BG ∨ w ∈ S} := by
    ext w; simp [ZBS, Set.mem_ofPred_eq]
  have hZBS_reg : IsRegularOn T {w : V | w = z ∨ w ∈ BG ∨ w ∈ S} := by
    rw [← hZBS_set]
    refine isRegularOn_of_induce (regular_induce_finset_of_forall_two_mul_lt hT fun w hw ↦ ?_)
    have hsplit : T.inDegree w =
        #(inNeighborFinset T w ZBS) + #(inNeighborFinset T w (Finset.univ \ ZBS)) := by
      have hdisj : Disjoint ZBS (Finset.univ \ ZBS) := disjoint_sdiff_self_right
      have hU : Finset.univ = ZBS ∪ (Finset.univ \ ZBS) := by
        ext v; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; tauto
      calc T.inDegree w
        _ = #(inNeighborFinset T w Finset.univ) := (card_inNeighborFinset_univ T w).symm
        _ = #(inNeighborFinset T w (ZBS ∪ (Finset.univ \ ZBS))) := by rw [← hU]
        _ = #(inNeighborFinset T w ZBS) + #(inNeighborFinset T w (Finset.univ \ ZBS)) :=
          card_inNeighborFinset_union hdisj
    have hcomp_eq : Finset.univ \ ZBS = insert x (insert y (AG ∪ CG)) := by
      ext v
      simp only [ZBS, mem_sdiff, mem_univ, mem_insert, mem_union, true_and, not_or]
      constructor
      · rintro ⟨hvz, hvBG, hvS⟩
        by_cases hvx : v = x
        · exact .inl hvx
        by_cases hvy : v = y
        · exact .inr (.inl hvy)
        have hvA₀ : v ∈ A₀ := by simp [A₀, hvx, hvy, hvS]
        by_cases hvPx : v ∈ Px
        · by_cases hvPy : v ∈ Py
          · have hvR : v ∈ R := by rw [hR_def]; exact mem_inter.mpr ⟨hvPx, hvPy⟩
            rw [hzR_eq, mem_singleton] at hvR
            exact absurd hvR hvz
          · exact .inr (.inr (.inl (mem_sdiff.mpr ⟨hvPx, fun h ↦ hvPy (mem_inter.mp h).2⟩)))
        · by_cases hvPy : v ∈ Py
          · exact .inr (.inr (.inr (mem_sdiff.mpr ⟨hvPy, fun h ↦ hvPx (mem_inter.mp h).1⟩)))
          · exact absurd (mem_sdiff.mpr ⟨hvA₀, by simp [hvPx, hvPy]⟩) hvBG
      · rintro (rfl | rfl | hvAG | hvCG)
        · exact ⟨hz_ne_x, fun h ↦ by have := hBG_sub_A₀ h; simp [A₀] at this, hxS⟩
        · exact ⟨hz_ne_y, fun h ↦ by have := hBG_sub_A₀ h; simp [A₀] at this, hyS⟩
        · refine ⟨fun h ↦ hz_not_AG (h ▸ hvAG),
            fun h ↦ Finset.disjoint_left.mp hdisj_AG_BG hvAG h,
            fun h ↦ Finset.disjoint_left.mp hdisj_AG_S hvAG h⟩
        · refine ⟨fun h ↦ hz_not_CG (h ▸ hvCG),
            fun h ↦ Finset.disjoint_right.mp hdisj_BG_CG hvCG h,
            fun h ↦ Finset.disjoint_left.mp hdisj_CG_S hvCG h⟩
    have hcomp_in : 2 * k ≤ #(inNeighborFinset T w (Finset.univ \ ZBS)) := by
      rw [hcomp_eq]
      simp only [ZBS, mem_insert, mem_union] at hw
      rcases hw with rfl | hwBG | hwS
      · have hdisj' : Disjoint ({x} : Finset V) CG := Finset.disjoint_singleton_left.mpr fun h ↦ by
          have := hCG_sub_A₀ h; simp [A₀] at this
        refine le_trans (b := #(insert x CG)) ?_ (Finset.card_le_card fun v hv ↦ ?_)
        · rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj'), hCG_eq]
          omega
        · refine mem_inNeighborFinset.mpr ⟨?_, ?_⟩
          · simp only [mem_insert, mem_union] at hv ⊢
            rcases hv with rfl | hv
            · exact .inl rfl
            · exact .inr (.inr (.inr hv))
          · rcases mem_insert.mp hv with rfl | hv
            · exact hxz
            · exact hCG_dom_z v hv
      · have hdisj' : Disjoint ({y} : Finset V) AG := Finset.disjoint_singleton_left.mpr fun h ↦ by
          have := hAG_sub_A₀ h; simp [A₀] at this
        refine le_trans (b := #(insert y AG)) ?_ (Finset.card_le_card fun v hv ↦ ?_)
        · rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj'), hAG_eq]
          omega
        · refine mem_inNeighborFinset.mpr ⟨?_, ?_⟩
          · simp only [mem_insert, mem_union] at hv ⊢
            rcases hv with rfl | hv
            · exact .inr (.inl rfl)
            · exact .inr (.inr (.inl hv))
          · rcases mem_insert.mp hv with rfl | hv
            · exact hyBG w hwBG
            · exact dominatesSet_iff.mp hAG_dom_BG v hv w hwBG
      · have hdisj' : Disjoint ({x} : Finset V) AG := Finset.disjoint_singleton_left.mpr fun h ↦ by
          have := hAG_sub_A₀ h; simp [A₀] at this
        refine le_trans (b := #(insert x AG)) ?_ (Finset.card_le_card fun v hv ↦ ?_)
        · rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj'), hAG_eq]
          omega
        · refine mem_inNeighborFinset.mpr ⟨?_, ?_⟩
          · simp only [mem_insert, mem_union] at hv ⊢
            rcases hv with rfl | hv
            · exact .inl rfl
            · exact .inr (.inr (.inl hv))
          · rcases mem_insert.mp hv with rfl | hv
            · exact hxS_dom w hwS
            · exact dominatesSet_iff.mp hAG_dom_S v hv w hwS
    have hdw := (hdeg_all w).1
    omega
  refine ⟨z, AG, BG, CG, isFamilyGPartition_iff.mpr ⟨hk1, hreg, by rw [hcard, hn_eq]; omega,
    hne, hz_ne_x, hz_ne_y,
    ⟨fun h ↦ by have := hAG_sub_A₀ h; simp [A₀] at this,
     fun h ↦ by have := hBG_sub_A₀ h; simp [A₀] at this,
     fun h ↦ by have := hCG_sub_A₀ h; simp [A₀] at this, hxS⟩,
    ⟨fun h ↦ by have := hAG_sub_A₀ h; simp [A₀] at this,
     fun h ↦ by have := hBG_sub_A₀ h; simp [A₀] at this,
     fun h ↦ by have := hCG_sub_A₀ h; simp [A₀] at this, hyS⟩,
    ⟨hz_not_AG, hz_not_BG, hz_not_CG, hz_not_S⟩,
    hdisj_AG_BG, hdisj_AG_CG, hdisj_AG_S, hdisj_BG_CG, hdisj_BG_S, hdisj_CG_S,
    hAG_eq, hCG_eq, hBG_card, rfl,
    isRegularOn_of_induce hAG_reg, isRegularOn_of_induce hCG_reg, hZBS_reg,
    hAG_dom_BG, hAG_dom_S, hBG_dom_CG, hS_dom_CG, hCG_dom_AG, hCG_dom_z, hz_dom_AG,
    ⟨hxy, hxz, fun a ha ↦ (mem_outNeighborFinset.mp (mem_sdiff.mp ha).1).2, hxS_dom⟩,
    ⟨hzy, fun c hc ↦ (mem_inNeighborFinset.mp (mem_sdiff.mp hc).1).2, hSy_dom⟩,
    ⟨hyAG, hyBG⟩, ⟨hBGx, hCGx⟩⟩⟩

/-- If `T` is a regular tournament of order `2n + 1` (`n ≥ 3`), `S ⊆ V(T)` with `3 * #S + 1 ≤ n`,
and `x ≠ y` lie outside `S`, then either `T - S` has a directed `(x, y)`-path of length `3`, or
`T` belongs to `IsFamilyGTournament`. -/
theorem lemma_3_2_i [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hn : 3 ≤ n) {S : Finset V} (hS : 3 * #S + 1 ≤ n)
    {x y : V} (hne : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) :
    (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 ∨
      IsFamilyGTournament T :=
  (exists_hasDirectedPathOfLength_three_or_isFamilyGPartition hreg
      hcard hn hS hne hxS hyS).imp_right
    fun ⟨z, A, B, C, hpart⟩ ↦ isFamilyGTournament_iff.mpr ⟨#S, x, y, z, A, B, C, S, hpart⟩

private lemma hasPath3_of_xy {T : Digraph V} {S : Finset V} {x a c y : V}
    (hxS : x ∉ S) (hyS : y ∉ S) (haS : a ∉ S) (hcS : c ∉ S)
    (hne : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hca : c ≠ a)
    (h1 : T.Adj x a) (h2 : T.Adj a c) (h3 : T.Adj c y) :
    (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 := by
  refine ⟨[⟨x, hxS⟩, ⟨a, haS⟩, ⟨c, hcS⟩, ⟨y, hyS⟩], ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩, rfl⟩
  · simp [hax.symm, hcx.symm, hne, hca.symm, hay, hcy]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true]
    exact ⟨h1, h2, h3⟩

private lemma hasPath4_of_xy {T : Digraph V} {S : Finset V} {x a z v y : V}
    (hxS : x ∉ S) (hyS : y ∉ S) (haS : a ∉ S) (hzS : z ∉ S) (hvS : v ∉ S)
    (hne : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (haz : a ≠ z) (hav : a ≠ v) (hzv : z ≠ v)
    (h1 : T.Adj x a) (h2 : T.Adj a z) (h3 : T.Adj z v) (h4 : T.Adj v y) :
    (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 4 := by
  refine ⟨[⟨x, hxS⟩, ⟨a, haS⟩, ⟨z, hzS⟩, ⟨v, hvS⟩, ⟨y, hyS⟩], ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩, rfl⟩
  · simp [hax.symm, hzx.symm, hvx.symm, hne, haz, hav, hay, hzv, hzy, hvy]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, induce_adj, and_true]
    exact ⟨h1, h2, h3, h4⟩

/-- If `T` is a regular tournament of order `2n + 1` (`n ≥ 5`), `S ⊆ V(T)` with `2 * #S ≤ n`,
`x ≠ y` lie outside `S`, and `T - S` has no directed `(x, y)`-path of length `3`, then `T - S`
has a directed `(x, y)`-path of length `4`. -/
theorem lemma_3_2_ii [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hn : 5 ≤ n) {S : Finset V} (hS : 2 * #S ≤ n)
    {x y : V} (hne : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S)
    (hno3 : ¬ (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3) :
    (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 4 := by
  classical
  by_contra hno4
  have hT := hreg.isTournament
  have hx0 : Nonempty V := ⟨x⟩
  have hdeg_all : ∀ w : V, T.inDegree w = n ∧ T.outDegree w = n := by
    intro w
    obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
    have : n' = n := by omega
    subst this; exact hd' w
  obtain ⟨hR_le, hPx_ge, hPy_ge, hPxR_ge, hPyR_ge, hdom_ca⟩ :=
    not_hasDirectedPathOfLength_three_common hreg hcard hne hxS hyS hno3
  set A₀ : Finset V := Finset.univ \ (insert x (insert y S)) with hA₀_def
  set Px : Finset V := outNeighborFinset T x A₀ with hPx_def
  set Py : Finset V := inNeighborFinset T y A₀ with hPy_def
  set R : Finset V := Px ∩ Py with hR_def
  have hx_notA₀ : x ∉ A₀ := fun h ↦ by simp [A₀] at h
  have hA₀_sub : ∀ {w}, w ∈ A₀ → w ≠ x ∧ w ≠ y ∧ w ∉ (S : Set V) := by
    intro w hw
    rw [hA₀_def] at hw
    simp only [mem_sdiff, mem_univ, mem_insert, true_and, not_or] at hw
    exact ⟨hw.1, hw.2.1, fun h ↦ hw.2.2 (Finset.mem_coe.mp h)⟩
  have hPxR_ne : (Px \ R).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu_mem, hu_out_le⟩ := exists_two_mul_outDegreeIn_le hT hPxR_ne
  have hu_Px : u ∈ Px := (mem_sdiff.mp hu_mem).1
  have hu_notPy : u ∉ Py := fun h ↦ (mem_sdiff.mp hu_mem).2 (mem_inter.mpr ⟨hu_Px, h⟩)
  have huA₀ : u ∈ A₀ := (outNeighborFinset_subset T x A₀) hu_Px
  obtain ⟨hux_ne, huy_ne, huS⟩ := hA₀_sub huA₀
  have hxu : T.Adj x u := (mem_outNeighborFinset.mp hu_Px).2
  have hux_not : ¬ T.Adj u x := hT.isOriented.not_adj_symm hxu
  have huy_not : ¬ T.Adj u y := fun h ↦ hu_notPy (mem_inNeighborFinset.mpr ⟨huA₀, h⟩)
  have hu_out_A₀ : n - #S ≤ #(outNeighborFinset T u A₀) := by
    have hsub : outNeighborFinset T u (Finset.univ \ S) ⊆ outNeighborFinset T u A₀ := by
      intro w hw
      obtain ⟨hwS, huw⟩ := mem_outNeighborFinset.mp hw
      rw [mem_sdiff] at hwS
      have hwx : w ≠ x := fun h ↦ hux_not (h ▸ huw)
      have hwy : w ≠ y := fun h ↦ huy_not (h ▸ huw)
      exact mem_outNeighborFinset.mpr ⟨by simp [A₀, hwS.2, hwx, hwy], huw⟩
    exact (sub_card_le_outNeighborFinset_sdiff hreg hcard (S := S) u).trans
      (Finset.card_le_card hsub)
  have hu_in_Px : outNeighborFinset T u Px ⊆ outNeighborFinset T u (Px \ R) := by
    intro w hw
    obtain ⟨hwPx, huw⟩ := mem_outNeighborFinset.mp hw
    refine mem_outNeighborFinset.mpr ⟨mem_sdiff.mpr ⟨hwPx, fun hwR ↦ hno3 ?_⟩, huw⟩
    have hwPy : w ∈ Py := Finset.inter_subset_right hwR
    have hwA₀ : w ∈ A₀ := (outNeighborFinset_subset T x A₀) hwPx
    obtain ⟨hwx_ne, hwy_ne, hwS⟩ := hA₀_sub hwA₀
    have huw_ne : u ≠ w := hT.isLoopless.ne_of_adj huw
    exact hasPath3_of_xy hxS hyS huS hwS hne hux_ne huy_ne hwx_ne hwy_ne huw_ne.symm
      hxu huw (mem_inNeighborFinset.mp hwPy).2
  have h2step_bound : 2 * (n - #S) + 1 ≤ #(Px \ R) + 2 * #(twoStepOutFinset T x A₀) := by
    have h1 := card_outNeighborFinset_le_twoStepOut hx_notA₀ hu_Px
    rw [← hPx_def] at h1
    have h2 : #(outNeighborFinset T u Px) ≤ #(outNeighborFinset T u (Px \ R)) :=
      Finset.card_le_card hu_in_Px
    omega
  have hPyR_ne : (Py \ R).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv_mem, hv_out_ge⟩ := exists_two_mul_outDegreeIn_ge hT hPyR_ne
  have hv_Py : v ∈ Py := (mem_sdiff.mp hv_mem).1
  have hv_notPx : v ∉ Px := fun h ↦ (mem_sdiff.mp hv_mem).2 (mem_inter.mpr ⟨h, hv_Py⟩)
  have hvA₀ : v ∈ A₀ := (inNeighborFinset_subset T y A₀) hv_Py
  obtain ⟨hvx_ne, hvy_ne, hvS⟩ := hA₀_sub hvA₀
  have hvy : T.Adj v y := (mem_inNeighborFinset.mp hv_Py).2
  have hvx : T.Adj v x := (hT.adj_iff_not_adj hvx_ne).mpr fun hxv ↦
    hv_notPx (mem_outNeighborFinset.mpr ⟨hvA₀, hxv⟩)
  have hdisj_two_PyR : Disjoint (twoStepOutFinset T x A₀) (Py \ R) := by
    rw [Finset.disjoint_left]
    intro z hz hzPyR
    obtain ⟨hzA₀, hzx, hz_notx, a, haA₀, hxa, haz⟩ := mem_twoStepOutFinset.mp hz
    have hzPy : z ∈ Py := (mem_sdiff.mp hzPyR).1
    have ha_Px : a ∈ Px := mem_outNeighborFinset.mpr ⟨haA₀, hxa⟩
    have haz_ne : z ≠ a := fun heq ↦ hz_notx (heq ▸ hxa)
    obtain ⟨hax_ne, hay_ne, haS⟩ := hA₀_sub haA₀
    obtain ⟨hzx_ne, hzy_ne, hzS⟩ := hA₀_sub hzA₀
    exact hno3 (hasPath3_of_xy hxS hyS haS hzS hne hax_ne hay_ne hzx_ne hzy_ne haz_ne
      hxa haz (mem_inNeighborFinset.mp hzPy).2)
  have hv_dom_two : ∀ z ∈ twoStepOutFinset T x A₀, T.Adj v z := by
    intro z hz
    have hzv_ne : z ≠ v := fun heq ↦
      Finset.disjoint_left.mp hdisj_two_PyR hz (heq ▸ hv_mem)
    refine (hT.adj_iff_not_adj hzv_ne.symm).mpr fun hzv ↦ hno4 ?_
    obtain ⟨hzA₀, _, hz_notx, a, haA₀, hxa, haz⟩ := mem_twoStepOutFinset.mp hz
    have ha_Px : a ∈ Px := mem_outNeighborFinset.mpr ⟨haA₀, hxa⟩
    have haz_ne : a ≠ z := fun heq ↦ hz_notx (heq ▸ hxa)
    have hav_ne : a ≠ v := fun heq ↦ hv_notPx (heq ▸ ha_Px)
    obtain ⟨hax_ne, hay_ne, haS⟩ := hA₀_sub haA₀
    obtain ⟨hzx_ne, hzy_ne, hzS⟩ := hA₀_sub hzA₀
    exact hasPath4_of_xy hxS hyS haS hzS hvS hne hax_ne hay_ne hzx_ne hzy_ne hvx_ne hvy_ne
      haz_ne hav_ne hzv_ne hxa haz hzv hvy
  have hv_dom_Px : ∀ a ∈ Px, T.Adj v a := fun a ha ↦
    hdom_ca v hv_Py a ha fun hva ↦ hv_notPx (hva ▸ ha)
  have hsub_v : ({x, y} ∪ Px ∪ twoStepOutFinset T x A₀ ∪ outNeighborFinset T v (Py \ R)) ⊆
      outNeighborFinset T v Finset.univ := by
    intro w hw
    refine mem_outNeighborFinset.mpr ⟨mem_univ w, ?_⟩
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (((rfl | rfl) | hw) | hw) | hw
    · exact hvx
    · exact hvy
    · exact hv_dom_Px w hw
    · exact hv_dom_two w hw
    · exact (mem_outNeighborFinset.mp hw).2
  have hdisj_xy_Px : Disjoint ({x, y} : Finset V) Px := by
    rw [Finset.disjoint_left]
    intro w hw hwPx
    have hwA₀ := (outNeighborFinset_subset T x A₀) hwPx
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [A₀] at hwA₀
  have hdisj_xyPx_two : Disjoint ({x, y} ∪ Px) (twoStepOutFinset T x A₀) := by
    rw [Finset.disjoint_left]
    intro w hw hwtwo
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (hwx | hwy) | hwPx
    · exact hx_notA₀ (hwx ▸ (twoStepOutFinset_subset T x A₀) hwtwo)
    · exact (hA₀_sub (hwy ▸ (twoStepOutFinset_subset T x A₀) hwtwo)).2.1 rfl
    · rw [hPx_def] at hwPx
      exact Finset.disjoint_left.mp (disjoint_outNeighborFinset_twoStepOutFinset T x A₀) hwPx hwtwo
  have hdisj_v_out :
      Disjoint ({x, y} ∪ Px ∪ twoStepOutFinset T x A₀) (outNeighborFinset T v (Py \ R)) := by
    rw [Finset.disjoint_left]
    intro w hw hwout
    have hwPyR := (outNeighborFinset_subset T v (Py \ R)) hwout
    have hwA₀ := (inNeighborFinset_subset T y A₀) (mem_sdiff.mp hwPyR).1
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with ((rfl | rfl) | hwPx) | hwtwo
    · simp [A₀] at hwA₀
    · simp [A₀] at hwA₀
    · exact (mem_sdiff.mp hwPyR).2 (mem_inter.mpr ⟨hwPx, (mem_sdiff.mp hwPyR).1⟩)
    · exact Finset.disjoint_left.mp hdisj_two_PyR hwtwo hwPyR
  have hv_card := Finset.card_le_card hsub_v
  rw [Finset.card_union_of_disjoint hdisj_v_out, Finset.card_union_of_disjoint hdisj_xyPx_two,
    Finset.card_union_of_disjoint hdisj_xy_Px, Finset.card_pair hne, card_outNeighborFinset_univ T,
    (hdeg_all v).2] at hv_card
  have hPx_R_eq : #(Px \ R) + #R = #Px := by
    have hsub : R ⊆ Px := Finset.inter_subset_left
    have hle : #R ≤ #Px := Finset.card_le_card hsub
    have hs := Finset.card_sdiff_of_subset hsub
    omega
  have hPy_R_eq : #(Py \ R) + #R = #Py := by
    have hsub : R ⊆ Py := Finset.inter_subset_right
    have hle : #R ≤ #Py := Finset.card_le_card hsub
    have hs := Finset.card_sdiff_of_subset hsub
    omega
  omega

/-- Combined deleted-subtournament `3`-path dichotomy and `4`-path fallback for regular
tournaments of order `2n + 1`. -/
theorem lemma_3_2 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) :
    (3 ≤ n → ∀ {S : Finset V}, 3 * #S + 1 ≤ n →
      ∀ {x y : V}, x ≠ y → (hxS : x ∉ S) → (hyS : y ∉ S) →
      (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 ∨
        IsFamilyGTournament T) ∧
    (5 ≤ n → ∀ {S : Finset V}, 2 * #S ≤ n →
      ∀ {x y : V}, x ≠ y → (hxS : x ∉ S) → (hyS : y ∉ S) →
      ¬ (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 3 →
      (T.induce ((S : Set V)ᶜ)).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ 4) :=
  ⟨fun hn _ hS _ _ hne hxS hyS ↦ lemma_3_2_i hreg hcard hn hS hne hxS hyS,
   fun hn _ hS _ _ hne hxS hyS hno3 ↦ lemma_3_2_ii hreg hcard hn hS hne hxS hyS hno3⟩

end Lemma32

end Papers.arxiv_2112_08807
