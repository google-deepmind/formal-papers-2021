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
# Classification of $h^1(c) = 1$ Coronas at Degree $m = 7$

Formalization of the $h^1(c) = 1$ characterization on Figure 5 (`fib.tex:2630–2701`)
in Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`), proved
under standard Lean axioms.

## Main declarations

- `IdealSet.hOne_eq_one_m7_iff`.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

open SmallCoronas
attribute [local instance] fintypeCoronaDeg

private def paths8Lit : List (List (ℕ × ℕ)) :=
  [
    [(1, 0), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)],
    [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (1, 1), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (1, 1), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (1, 1), (3, 4), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (5, 3), (3, 2), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (5, 3), (3, 2), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (7, 4), (5, 3), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (4, 3), (5, 4), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (5, 3), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (5, 2), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (5, 2), (2, 1), (3, 2), (1, 1), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (5, 2), (2, 1), (5, 3), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (5, 2), (2, 1), (3, 2), (4, 3), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (3, 1), (5, 2), (7, 3), (2, 1), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (1, 2), (3, 7), (2, 5), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (1, 2), (1, 3), (1, 4), (1, 5), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (3, 4), (2, 3), (1, 2), (2, 5), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (3, 4), (2, 3), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (3, 5), (1, 2), (2, 5), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (3, 5), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (4, 5), (3, 4), (2, 3), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (3, 5), (4, 7), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (2, 3), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (3, 4), (2, 3), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (1, 1), (2, 3), (3, 5), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (3, 4), (2, 3), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (1, 1), (2, 3), (3, 5), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (2, 1), (1, 1), (2, 3), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (2, 1), (3, 2), (4, 3), (1, 1), (2, 3), (1, 2), (1, 3), (0, 1)],
    [(1, 0), (4, 1), (3, 1), (5, 2), (2, 1), (3, 2), (1, 1), (1, 2), (0, 1)],
    [(1, 0), (2, 1), (1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (1, 4), (0, 1)],
    [(1, 0), (3, 1), (2, 1), (3, 2), (1, 1), (2, 3), (1, 2), (1, 3), (0, 1)]
  ]

private lemma enumByDeg8_paths_eq : (enumByDeg 8).map Prod.snd = paths8Lit := by decide

private def openEdgeCountWith (m : ℕ) (ps : List (List (ℕ × ℕ))) (p : List (ℕ × ℕ)) : ℕ :=
  ((List.range m).filter fun i ↦
    match p[i]?, p[i + 1]? with
    | some a, some b =>
      ps.contains (p.take (i + 1) ++ [(a.1 + b.1, a.2 + b.2)] ++ p.drop (i + 1))
    | _, _ => false).length

private lemma openEdgeCountWith_eq (m : ℕ) (p : List (ℕ × ℕ)) :
    openEdgeCountWith m ((enumByDeg (m + 1)).map Prod.snd) p = openEdgeCount m p := rfl

private def h1Pred (x : DNACode × List (ℕ × ℕ)) : Bool :=
  let h1Codes : List DNACode :=
    [[[-1], [0, -1, 0]], [[-1], [0, 1, 0]], [[1], [0, -1, 0]], [[1], [0, 1, 0]]]
  let h1 := 2 * ((List.range x.2.length).filter (isMaxIdx x.2)).length -
    openEdgeCountWith 7 paths8Lit x.2
  ((h1 == 1) == h1Codes.contains x.1) && ((h1 == 0) || (h1 == 1))

private lemma hchk_0 : (((enumByDeg 7).take 6).all h1Pred) = true := by decide
private lemma hchk_1 : ((((enumByDeg 7).drop 6).take 6).all h1Pred) = true := by decide
private lemma hchk_2 : ((((enumByDeg 7).drop 12).take 7).all h1Pred) = true := by decide
private lemma hchk_3 : (((enumByDeg 7).drop 19).all h1Pred) = true := by decide

/-- At degree $m = 7$, $h^1(c) = 1$ holds precisely for the four coronas with DNA
`((-1), (0, -1, 0))`, `((-1), (0, 1, 0))`, `((1), (0, -1, 0))`, and `((1), (0, 1, 0))`, and all
other $22$ coronas in $\mathcal{K}_7$ have $h^1(c) = 0$ (Figure 5, `fib.tex:2630–2701`). -/
theorem hOne_eq_one_m7_iff (c : CoronaDeg 7) :
    (c.1.1.hOne = 1 ↔
      dnaToCode c.1.dnaList ∈
        ([[[-1], [0, -1, 0]], [[-1], [0, 1, 0]], [[1], [0, -1, 0]], [[1], [0, 1, 0]]] :
          List DNACode)) ∧
    (c.1.1.hOne = 0 ∨ c.1.1.hOne = 1) := by
  let L := dnaToCode c.1.dnaList
  have hL : (L, vertexPairs c.1.1) ∈ enumByDeg 7 := by
    have hv := validCode_dnaToCode (Corona.isValidDNA_dnaList c.1)
    have hvp : vertexPairs c.1.1 = evalCodePath L := by
      rw [← evalDNA_codeToDNA_vertexList L hv]
      change _ = (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1.vertexList.map
        (fun v ↦ (v.x, v.y))
      rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList]; rfl
    have hm : codeTargetDeg 1 L = 7 := by
      rw [← m_evalDNA_codeToDNA L hv]
      change (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1.m = 7
      rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList]; exact c.2
    exact (mem_enumByDeg_iff 7 L (vertexPairs c.1.1)).mpr ⟨hv, hm, hvp⟩
  have h1 := SmallCoronas.hOnePath_eq c (by omega) (nonempty_iff_two_le_m.mpr (by rw [c.2]; omega))
  rw [← h1]
  let h1Codes : List DNACode :=
    [[[-1], [0, -1, 0]], [[-1], [0, 1, 0]], [[1], [0, -1, 0]], [[1], [0, 1, 0]]]
  change (hOnePath 7 (vertexPairs c.1.1) = 1 ↔ L ∈ h1Codes) ∧
    (hOnePath 7 (vertexPairs c.1.1) = 0 ∨ hOnePath 7 (vertexPairs c.1.1) = 1)
  have hall : (enumByDeg 7).all (fun x ↦
      ((hOnePath 7 x.2 == 1) == h1Codes.contains x.1) &&
      ((hOnePath 7 x.2 == 0) || (hOnePath 7 x.2 == 1))) = true := by
    have hchk : (enumByDeg 7).all h1Pred = true := by
      have hdrop6 : (enumByDeg 7).drop 6 =
          ((enumByDeg 7).drop 6).take 6 ++ (enumByDeg 7).drop 12 := by
        conv_lhs => rw [← List.take_append_drop 6 ((enumByDeg 7).drop 6), List.drop_drop]
      have hdrop12 : (enumByDeg 7).drop 12 =
          ((enumByDeg 7).drop 12).take 7 ++ (enumByDeg 7).drop 19 := by
        conv_lhs => rw [← List.take_append_drop 7 ((enumByDeg 7).drop 12), List.drop_drop]
      conv_lhs => rw [← List.take_append_drop 6 (enumByDeg 7), hdrop6, hdrop12]
      rw [List.all_append, List.all_append, List.all_append, hchk_0, hchk_1, hchk_2, hchk_3]
      rfl
    rw [List.all_eq_true] at hchk ⊢
    intro x hx
    have h1 := hchk x hx
    dsimp only [h1Pred] at h1
    rw [← enumByDeg8_paths_eq] at h1
    simpa only [hOnePath, show ¬ (7 : ℕ) ≤ 1 by decide, ↓reduceIte, openEdgeCountWith_eq]
      using h1
  have hcheck := List.all_eq_true.mp hall (L, vertexPairs c.1.1) hL
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem] at hcheck
  exact ⟨by constructor <;> intro h <;> simp_all, hcheck.2⟩


end IdealSet

end Papers.arxiv_2105_14537

end
