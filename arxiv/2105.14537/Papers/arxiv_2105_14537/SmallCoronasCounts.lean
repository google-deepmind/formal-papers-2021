module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Papers.arxiv_2105_14537.SmallCoronasBase

/-!
# Small-Corona Counts and Degree $m \le 6$ Cohomology Vanishing

Formalization of Figure 4 (`fib.tex:1688–2357`) and the degree-$7$ total count
(Figure 5, `fib.tex:2358–2869`) in Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`), proved under standard Lean axioms.

## Main declarations

- `IdealSet.card_coronaDeg_one`..`IdealSet.card_coronaDeg_seven` (`1, 1, 2, 3, 6, 12, 26`).
- `IdealSet.hZero_eq_zero_of_le_four`, `IdealSet.hOne_eq_zero_of_le_six`,
  `IdealSet.card_coronaEdge_le_six`, `IdealSet.m5_nonclosed_witnesses`.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

open SmallCoronas
attribute [local instance] fintypeCoronaDeg

/-- $|\mathcal{K}_1| = 1$ (Figure 4, level 1). -/
theorem card_coronaDeg_one : Fintype.card (CoronaDeg 1) = 1 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 1).trans (by decide)

/-- $|\mathcal{K}_2| = 1$ (Figure 4, level 2). -/
theorem card_coronaDeg_two : Fintype.card (CoronaDeg 2) = 1 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 2).trans (by decide)

/-- $|\mathcal{K}_3| = 2$ (Figure 4, level 3). -/
theorem card_coronaDeg_three : Fintype.card (CoronaDeg 3) = 2 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 3).trans (by decide)

/-- $|\mathcal{K}_4| = 3$ (Figure 4, level 4). -/
theorem card_coronaDeg_four : Fintype.card (CoronaDeg 4) = 3 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 4).trans (by decide)

/-- $|\mathcal{K}_5| = 6$ (Figure 4, level 5). -/
theorem card_coronaDeg_five : Fintype.card (CoronaDeg 5) = 6 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 5).trans (by decide)

/-- $|\mathcal{K}_6| = 12$ (Figure 4, level 6). -/
theorem card_coronaDeg_six : Fintype.card (CoronaDeg 6) = 12 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 6).trans (by decide)

/-- $|\mathcal{K}_7| = 26$ (Figure 5, level 7). -/
theorem card_coronaDeg_seven : Fintype.card (CoronaDeg 7) = 26 :=
  (SmallCoronas.card_coronaDeg_eq_enumByDeg_length 7).trans (by decide)

/-- Every nonempty corona of degree $2 \le m \le 4$ has $h^\circ(c) = 0$ (Figure 4). -/
theorem hZero_eq_zero_of_le_four {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (c : CoronaDeg m) :
    c.1.1.hZero = 0 := by
  have hcn : c.1.1.carrier.Nonempty := nonempty_iff_two_le_m.mpr (by rw [c.2]; exact hm2)
  rw [← SmallCoronas.hZeroPath_eq c hcn]
  have hall : ∀ n ∈ [2, 3, 4],
      ((enumByDeg n).map Prod.snd).all (fun p ↦ hZeroPath n p == 0) = true := by decide
  exact beq_iff_eq.mp
    (List.all_eq_true.mp (hall m (by simp; omega)) _ (SmallCoronas.vertexPairs_mem_enumByDeg c))

/-- Every nonempty corona of degree $2 \le m \le 6$ has $h^1(c) = 0$ (Figure 4). -/
theorem hOne_eq_zero_of_le_six {m : ℕ} (hm2 : 2 ≤ m) (hm6 : m ≤ 6) (c : CoronaDeg m) :
    c.1.1.hOne = 0 := by
  have hcn : c.1.1.carrier.Nonempty := nonempty_iff_two_le_m.mpr (by rw [c.2]; exact hm2)
  rw [← SmallCoronas.hOnePath_eq c hm2 hcn]
  have h25 : ∀ n ∈ [2, 3, 4, 5],
      ((enumByDeg n).map Prod.snd).all (fun p ↦ hOnePath n p == 0) = true := by decide
  have h6 : ((enumByDeg 6).map Prod.snd).all (fun p ↦ hOnePath 6 p == 0) = true := by decide
  have hall : ((enumByDeg m).map Prod.snd).all (fun p ↦ hOnePath m p == 0) = true := by
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl | rfl | rfl
    · exact h25 2 (by simp)
    · exact h25 3 (by simp)
    · exact h25 4 (by simp)
    · exact h25 5 (by simp)
    · exact h6
  exact beq_iff_eq.mp
    (List.all_eq_true.mp hall _ (SmallCoronas.vertexPairs_mem_enumByDeg c))

private lemma card_edges_deg (m : ℕ) :
    (∑ c : CoronaDeg m, c.1.1.openEdges.card) =
      ((enumByDeg m).map (fun x ↦ openEdgeCount m x.2)).sum := by
  have hsum1 : (∑ c : CoronaDeg m, c.1.1.openEdges.card) =
      ∑ c : CoronaDeg m, openEdgeCount m (vertexPairs c.1.1) :=
    Finset.sum_congr rfl fun c _ ↦ (SmallCoronas.openEdgeCount_eq c).symm
  rw [hsum1]
  have hvp_eq : ∀ c : CoronaDeg m,
      vertexPairs c.1.1 = evalCodePath (coronaDegEquivCode m c).1 := fun c ↦ by
    change vertexPairs c.1.1 = evalCodePath (dnaToCode c.1.dnaList)
    have hvalid : validCode (dnaToCode c.1.dnaList) = true :=
      validCode_dnaToCode (Corona.isValidDNA_dnaList c.1)
    rw [← evalDNA_codeToDNA_vertexList _ hvalid]
    change _ = (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1.vertexList.map
      (fun v ↦ (v.x, v.y))
    rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList]; rfl
  have hsum2 : (∑ c : CoronaDeg m, openEdgeCount m (vertexPairs c.1.1)) =
      ∑ c : CoronaDeg m, openEdgeCount m (evalCodePath (coronaDegEquivCode m c).1) :=
    Finset.sum_congr rfl fun c _ ↦ by rw [hvp_eq c]
  rw [hsum2]
  let e1 : CoronaDeg m ≃ {x : DNACode × List (ℕ × ℕ) // x ∈ enumByDeg m} :=
    (coronaDegEquivCode m).trans
      { toFun := fun L ↦ ⟨(L.1, evalCodePath L.1),
          (mem_enumByDeg_iff m L.1 _).mpr ⟨L.2.1, L.2.2, rfl⟩⟩
        invFun := fun x ↦ ⟨x.1.1, ((mem_enumByDeg_iff m x.1.1 x.1.2).mp x.2).1,
          ((mem_enumByDeg_iff m x.1.1 x.1.2).mp x.2).2.1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext (Prod.ext rfl
          ((mem_enumByDeg_iff m x.1.1 x.1.2).mp x.2).2.2.symm) }
  have he1 : ∀ c : CoronaDeg m, (e1 c).1.2 = evalCodePath (coronaDegEquivCode m c).1 :=
    fun _ ↦ rfl
  let _inst : Fintype {x : DNACode × List (ℕ × ℕ) // x ∈ enumByDeg m} :=
    Fintype.ofEquiv (CoronaDeg m) e1
  rw [Fintype.sum_equiv e1 _ (fun x ↦ openEdgeCount m x.1.2) (fun c ↦ by rw [he1 c])]
  have hnodup : (enumByDeg m).Nodup := (SmallCoronas.nodup_enumByDeg_codes m).of_map Prod.fst
  let e2 : {x : DNACode × List (ℕ × ℕ) // x ∈ enumByDeg m} ≃
      {x : DNACode × List (ℕ × ℕ) // x ∈ (enumByDeg m).toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
  have hs2 : (∑ x : {x // x ∈ enumByDeg m}, openEdgeCount m x.1.2) =
      ∑ x : ↥(enumByDeg m).toFinset, openEdgeCount m x.1.2 :=
    Fintype.sum_equiv e2 _ (fun x ↦ openEdgeCount m x.1.2) (fun _ ↦ rfl)
  rw [hs2, Finset.sum_coe_sort (enumByDeg m).toFinset (fun x ↦ openEdgeCount m x.2),
    List.sum_toFinset _ hnodup]

/-- Total number of edges in $\mathcal{K}^1$ from $\mathcal{K}_m$ to $\mathcal{K}_{m+1}$ equals
`1, 2, 4, 8, 20` for $m = 1, 2, 3, 4, 5$ (Figure 4). -/
theorem card_coronaEdge_le_six :
    (∑ c : CoronaDeg 1, c.1.1.openEdges.card) = 1 ∧
    (∑ c : CoronaDeg 2, c.1.1.openEdges.card) = 2 ∧
    (∑ c : CoronaDeg 3, c.1.1.openEdges.card) = 4 ∧
    (∑ c : CoronaDeg 4, c.1.1.openEdges.card) = 8 ∧
    (∑ c : CoronaDeg 5, c.1.1.openEdges.card) = 20 := by
  have h14 : (∑ c : CoronaDeg 1, c.1.1.openEdges.card) = 1 ∧
      (∑ c : CoronaDeg 2, c.1.1.openEdges.card) = 2 ∧
      (∑ c : CoronaDeg 3, c.1.1.openEdges.card) = 4 ∧
      (∑ c : CoronaDeg 4, c.1.1.openEdges.card) = 8 := by
    simp only [card_edges_deg]; decide
  have h5 : (∑ c : CoronaDeg 5, c.1.1.openEdges.card) = 20 := by
    simp only [card_edges_deg]; decide
  exact ⟨h14.1, h14.2.1, h14.2.2.1, h14.2.2.2, h5⟩

/-- The first non-closed maximal points occur at $m = 5$, witnessed by DNA `((0), (0, -1))` and
`((0), (1, 0))` (Figure 4, level 5). -/
theorem m5_nonclosed_witnesses :
    let L₁ : DNACode := [[0], [0, -1]]
    let L₂ : DNACode := [[0], [1, 0]]
    validCode L₁ = true ∧ validCode L₂ = true ∧
      (Corona.evalDNA (codeToDNA L₁)).1.m = 5 ∧ (Corona.evalDNA (codeToDNA L₂)).1.m = 5 ∧
      (Corona.evalDNA (codeToDNA L₁)).1.hZero = 1 ∧
      (Corona.evalDNA (codeToDNA L₂)).1.hZero = 1 := by
  intro L₁ L₂
  have hv₁ : validCode L₁ = true := by decide
  have hv₂ : validCode L₂ = true := by decide
  have hm₁ : (Corona.evalDNA (codeToDNA L₁)).1.m = 5 := by
    rw [m_evalDNA_codeToDNA L₁ hv₁]; decide
  have hm₂ : (Corona.evalDNA (codeToDNA L₂)).1.m = 5 := by
    rw [m_evalDNA_codeToDNA L₂ hv₂]; decide
  let c₁ : CoronaDeg 5 := ⟨Corona.evalDNA (codeToDNA L₁), hm₁⟩
  let c₂ : CoronaDeg 5 := ⟨Corona.evalDNA (codeToDNA L₂), hm₂⟩
  refine ⟨hv₁, hv₂, hm₁, hm₂, ?_, ?_⟩
  · rw [← SmallCoronas.hZeroPath_eq c₁ (nonempty_iff_two_le_m.mpr (by rw [hm₁]; omega))]
    rw [show vertexPairs c₁.1.1 = evalCodePath L₁ from evalDNA_codeToDNA_vertexList L₁ hv₁]; decide
  · rw [← SmallCoronas.hZeroPath_eq c₂ (nonempty_iff_two_le_m.mpr (by rw [hm₂]; omega))]
    rw [show vertexPairs c₂.1.1 = evalCodePath L₂ from evalDNA_codeToDNA_vertexList L₂ hv₂]; decide


end IdealSet

end Papers.arxiv_2105_14537

end
