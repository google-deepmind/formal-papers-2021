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
public import Papers.arxiv_2105_14537.SmallCoronasCounts
public import Papers.arxiv_2105_14537.SmallCoronasM7

/-!
# Exhaustive Enumeration and Operator Analysis of Small Coronas ($m \le 7$)

Formalization of Figures 4 and 5 (`fib.tex:1688–2869`) and
the small-degree behavior of the corona number operator (7.8) (`fib.tex:2943–2960`) in
Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`), proved under standard Lean
axioms.

## Main declarations & source correspondence

- Pure computable DNA & boundary-path bridge: `SmallCoronas.DNACode`, `SmallCoronas.enumByDeg`,
  `SmallCoronas.evalCodePath`, `SmallCoronas.evalDNA_codeToDNA_vertexList`,
  `SmallCoronas.coronaDegEquivCode` (re-exported from `SmallCoronasBase`, `SmallCoronasCounts`,
  `SmallCoronasM7`).
- `fib.tex:1688–2357` (Figure 4): `IdealSet.card_coronaDeg_one`..
  `IdealSet.card_coronaDeg_six` (exact counts `1, 1, 2, 3, 6, 12` for $m = 1, \dots, 6$, totaling
  $25$ coronas), `IdealSet.hZero_eq_zero_of_le_four` (first non-closed maximal points occur at
  $m = 5$), `IdealSet.hOne_eq_zero_of_le_six` ($h^1(c) = 0$ for $2 \le m \le 6$), and
  `IdealSet.card_coronaEdge_le_six` (all $1, 2, 4, 8, 20$ edges of $\mathcal{K}^1$ for $m \le 6$).
- `fib.tex:2358–2869` (Figure 5): `IdealSet.card_coronaDeg_seven` ($26$ coronas at $m = 7$),
  `IdealSet.hOne_eq_one_m7_iff` (the exact four coronas with $h^1(c) = 1$, matching the four
  yellow-highlighted non-open-edge diagrams of Figure 5, `fib.tex:2630–2701`),
  `IdealSet.fig5_omitted_m7_coronas` (the two $m = 7$ coronas omitted from the $24$ TikZ diagrams
  of Figure 5: DNA `((0), (-1, -2))` and `((0), (2, 1))`).
- `fib.tex:2943–2960` ((7.8)): `IdealSet.coronaNumberOp_eq_diag_of_le_six`
  ($N[c] = e_c \cdot [c]$ for all $c \in \mathcal{K}_m$ with $m \le 6$) and
  `IdealSet.eq78_counterexample` (explicit counterexample at $m = 7$ with DNA `((-1), (0, -1, 0))`
  and `((-1), (0, 1, 0))` giving $[c'](N[c]) = -1$).

## Formalization notes

- **Omitted coronas and stray closed-point marker in Figure 5 (`arXiv:2105.14537v2`,
  `fib.tex:2358–2869`)**: There are $26$ coronas in $\mathcal{K}_7$
  (`IdealSet.card_coronaDeg_seven`), of which Figure 5 draws $24$ diagrams
  (`6 + 4 + 2 + 2 + 4 + 6`), omitting the two coronas with DNA `((0), (-1, -2))` and `((0), (2, 1))`
  (`IdealSet.fig5_omitted_m7_coronas`). In addition, the sixth (bottom-right) diagram in the
  rightmost column of Figure 5 (`fib.tex:2843–2853`, for DNA `((-5))`)
  includes a stray closed-point dot at `(1, 2)` (`fib.tex:2844`) copied from the fifth diagram
  above it (`fib.tex:2828–2838`).
- **Off-diagonal failure of $N[c] = e_c \cdot [c]$ at $m = 7$ in (7.8)
  (`arXiv:2105.14537v2`, `fib.tex:2943–2960`)**: Proved by
  `IdealSet.coronaNumberOp_eq_diag_of_le_six` ($m \le 6$) and
  `IdealSet.eq78_counterexample` ($m = 7$).
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 4: Exact Small-Corona Counts, Cohomology Vanishing, and Number-Operator Discrepancy -/

open SmallCoronas
attribute [local instance] fintypeCoronaDeg

/-- The two degree-$7$ coronas omitted from the $24$ TikZ diagrams of Figure 5 (
`fib.tex:2358–2869`), with DNA `((0), (-1, -2))` and `((0), (2, 1))`, and maximal sets
`{(3, 1), (3, 4)}` and `{(4, 3), (1, 3)}`. -/
theorem fig5_omitted_m7_coronas :
    let L₁ : DNACode := [[0], [-1, -2]]
    let L₂ : DNACode := [[0], [2, 1]]
    let c₁ := Corona.evalDNA (codeToDNA L₁)
    let c₂ := Corona.evalDNA (codeToDNA L₂)
    let pairEmb : PosRatPair ↪ ℕ × ℕ := ⟨(fun v ↦ (v.x, v.y)), fun _ _ h ↦
      PosRatPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
    let fig5MaxSets : List (List (ℕ × ℕ)) :=
      [ [(1, 6)], [(1, 5), (2, 1)], [(1, 4), (3, 2)], [(1, 4), (3, 1)],
        [(4, 5), (2, 1)], [(3, 4), (3, 2)], [(2, 3), (1, 4), (2, 1)],
        [(2, 3), (2, 5), (2, 1)], [(3, 1), (3, 2), (1, 3)], [(1, 3), (2, 3), (3, 2)],
        [(1, 3), (3, 5), (2, 1)], [(1, 3), (2, 1), (3, 4)], [(4, 3), (3, 1), (1, 2)],
        [(1, 2), (5, 3), (3, 1)], [(3, 1), (3, 2), (2, 3)], [(3, 1), (2, 3), (1, 3)],
        [(5, 2), (3, 2), (1, 2)], [(4, 1), (3, 2), (1, 2)], [(4, 3), (2, 3)],
        [(5, 4), (1, 2)], [(1, 3), (4, 1)], [(2, 3), (4, 1)], [(1, 2), (5, 1)], [(6, 1)] ]
    c₁.1.m = 7 ∧ c₂.1.m = 7 ∧ c₁ ≠ c₂ ∧
      c₁.1.maxSet.map pairEmb = {(3, 1), (3, 4)} ∧
      c₂.1.maxSet.map pairEmb = {(4, 3), (1, 3)} ∧
      (∀ s ∈ fig5MaxSets, s.toFinset ≠ c₁.1.maxSet.map pairEmb ∧
        s.toFinset ≠ c₂.1.maxSet.map pairEmb) ∧
      Fintype.card (CoronaDeg 7) = fig5MaxSets.length + 2 := by
  intro L₁ L₂ c₁ c₂ pairEmb fig5MaxSets
  have hv₁ : validCode L₁ = true := by decide
  have hv₂ : validCode L₂ = true := by decide
  have hm₁ : c₁.1.m = 7 := by dsimp [c₁]; rw [m_evalDNA_codeToDNA L₁ hv₁]; decide
  have hm₂ : c₂.1.m = 7 := by dsimp [c₂]; rw [m_evalDNA_codeToDNA L₂ hv₂]; decide
  have hvp₁ : vertexPairs c₁.1 = evalCodePath L₁ := evalDNA_codeToDNA_vertexList L₁ hv₁
  have hvp₂ : vertexPairs c₂.1 = evalCodePath L₂ := evalDNA_codeToDNA_vertexList L₂ hv₂
  have hne : c₁ ≠ c₂ := fun h ↦ by
    have hv_eq := congrArg (fun x : Corona ↦ vertexPairs x.1) h
    rw [hvp₁, hvp₂] at hv_eq
    exact absurd hv_eq (by decide)
  have hmax_map : ∀ c : IdealSet,
      c.maxSet.map pairEmb =
      (((List.range (vertexPairs c).length).filter (isMaxIdx (vertexPairs c))).filterMap
        (fun k ↦ (vertexPairs c)[k]?)).toFinset := by
    intro c
    ext ⟨px, py⟩
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_filterMap, List.mem_filter,
      List.mem_range, pairEmb]
    constructor
    · rintro ⟨v, hv, heqv⟩
      obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, maxSet_subset c hv, rfl⟩))
      refine ⟨k.1, ⟨by rw [length_vertexPairs]; exact k.2, isMaxIdx_iff.mpr ⟨v, hv, hk⟩⟩, ?_⟩
      have hk_len : k.1 < (vertexPairs c).length := by rw [length_vertexPairs]; exact k.2
      rw [List.getElem?_eq_getElem hk_len]
      simp only [vertexPairs, List.getElem_map, Option.some.injEq]
      have hvk_elem : c.vertexList[k.1]'(by rw [length_vertexList]; exact k.2) = c.vertex k :=
        Option.some.inj (by rw [vertex_def, ← List.getElem?_eq_getElem])
      have hkx : (c.vertex k).x = v.x := congrArg FareyVertex.x hk
      have hky : (c.vertex k).y = v.y := congrArg FareyVertex.y hk
      have hpx : (pairEmb v).1 = px := congrArg Prod.fst heqv
      have hpy : (pairEmb v).2 = py := congrArg Prod.snd heqv
      rw [hvk_elem]
      exact Prod.ext (hkx.trans hpx) (hky.trans hpy)
    · rintro ⟨k, ⟨hk_len, hk_max⟩, hk_some⟩
      have hk_m : k < c.m + 1 := by rwa [length_vertexPairs] at hk_len
      obtain ⟨v, hv, hvk⟩ := (isMaxIdx_iff (k := ⟨k, hk_m⟩)).mp hk_max
      rw [List.getElem?_eq_getElem hk_len] at hk_some
      simp only [vertexPairs, List.getElem_map, Option.some.injEq, Prod.mk.injEq]
        at hk_some
      have hkx : (c.vertex ⟨k, hk_m⟩).x = v.x := congrArg FareyVertex.x hvk
      have hky : (c.vertex ⟨k, hk_m⟩).y = v.y := congrArg FareyVertex.y hvk
      refine ⟨v, hv, Prod.ext (hkx.symm.trans hk_some.1) (hky.symm.trans hk_some.2)⟩
  have hmax₁ : c₁.1.maxSet.map pairEmb = {(3, 1), (3, 4)} := by
    rw [hmax_map, hvp₁]; decide
  have hmax₂ : c₂.1.maxSet.map pairEmb = {(4, 3), (1, 3)} := by
    rw [hmax_map, hvp₂]; decide
  refine ⟨hm₁, hm₂, hne, hmax₁, hmax₂, ?_, ?_⟩
  · intro s hs
    have hall : fig5MaxSets.all (fun s ↦
        !({(3, 1), (3, 4)} : Finset (ℕ × ℕ)) == s.toFinset &&
        !({(4, 3), (1, 3)} : Finset (ℕ × ℕ)) == s.toFinset) = true := by decide
    have hchk := List.all_eq_true.mp hall s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hchk
    rw [hmax₁, hmax₂]
    exact ⟨Ne.symm hchk.1, Ne.symm hchk.2⟩
  · rw [card_coronaDeg_seven]; rfl

/-- For every degree $m \le 6$ and every $c \in \mathcal{K}_m$, the corona number operator acts
diagonally: $N[c] = e_c \cdot [c]$ ((7.8) holds for $m \le 6$). -/
theorem coronaNumberOp_eq_diag_of_le_six {m : ℕ} (hm : m ≤ 6) (c : CoronaDeg m) :
    coronaNumberOp m (FreeAbelianGroup.of c) = eigenvalueE c.1.1 • FreeAbelianGroup.of c := by
  refine coronaNumberOp_eq_diag_of_commute m c (SmallCoronas.commutesOffDiag_of_path c ?_)
  have hm_pos : 1 ≤ m := by rw [← c.2]; exact c.1.1.one_le_m
  have hall : ∀ n ∈ [1, 2, 3, 4, 5, 6],
      ((enumByDeg n).map Prod.snd).all (commutesOffDiagPath n) = true := by decide
  exact List.all_eq_true.mp (hall m (by simp; omega)) _ (SmallCoronas.vertexPairs_mem_enumByDeg c)

/-- Explicit counterexample at degree $m = 7$ disproving diagonalization $N[c] = e_c \cdot [c]$ in
Equation (7.8) (`arXiv:2105.14537v2`, `fib.tex:2943–2960`): taking $c \in \mathcal{K}_7$ with DNA
`((-1), (0, -1, 0))` and $c' \in \mathcal{K}_7$ with DNA `((-1), (0, 1, 0))`, inserting the $4$-th
boundary mediant $(4, 3)$ of $c$ and removing the closed maximal point $v = c_3 = (5, 3) \in
\mathrm{cl}(c)$ yields $c' = (c \cup \{(4, 3)\}) \setminus \{(5, 3)\} \in \mathcal{K}_7$ while
$4 \notin \mathrm{op}(c)$, so $[c'](N[c]) = 0 - 1 = -1 \ne 0$. -/
theorem eq78_counterexample :
    let L : DNACode := [[-1], [0, -1, 0]]
    let L' : DNACode := [[-1], [0, 1, 0]]
    let c : Corona := Corona.evalDNA (codeToDNA L)
    let c' : Corona := Corona.evalDNA (codeToDNA L')
    c.1.m = 7 ∧ c'.1.m = 7 ∧ c ≠ c' ∧
      FreeAbelianGroup.toFinsupp (coronaNOp (FreeAbelianGroup.of c)) c' = -1 ∧
      coronaNOp (FreeAbelianGroup.of c) ≠ eigenvalueE c.1 • FreeAbelianGroup.of c := by
  intro L L' c c'
  have hv : validCode L = true := by decide
  have hv' : validCode L' = true := by decide
  have hm : c.1.m = 7 := by dsimp [c]; rw [m_evalDNA_codeToDNA L hv]; decide
  have hm' : c'.1.m = 7 := by dsimp [c']; rw [m_evalDNA_codeToDNA L' hv']; decide
  have hvp : vertexPairs c.1 = evalCodePath L := evalDNA_codeToDNA_vertexList L hv
  have hvp' : vertexPairs c'.1 = evalCodePath L' := evalDNA_codeToDNA_vertexList L' hv'
  have hne_c : c ≠ c' := fun h ↦ by
    have hv_eq := congrArg (fun x : Corona ↦ vertexPairs x.1) h
    rw [hvp, hvp'] at hv_eq
    exact absurd hv_eq (by decide)
  have hcn : c.1.carrier.Nonempty := nonempty_iff_two_le_m.mpr (by rw [hm]; omega)
  let cDeg : CoronaDeg 7 := ⟨c, hm⟩
  let i : Fin c.1.m := ⟨4, by rw [hm]; omega⟩
  have hk3 : 3 < c.1.m + 1 := by rw [hm]; omega
  have hmax3 : isMaxIdx (vertexPairs c.1) 3 = true := by rw [hvp]; decide
  have hmax3' : isMaxIdx (vertexPairs c.1) (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 = true := hmax3
  obtain ⟨v, hv_max, hvk3⟩ := isMaxIdx_iff.mp hmax3'
  have hki : (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 ≠ i.1 := by dsimp [i]; omega
  have hki1 : (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 ≠ i.1 + 1 := by dsimp [i]; omega
  have hne_mo : v ≠ (c.1.isFareyEdge_vertex i).mediant.mother := by
    have hiff := mediant_mother_eq_iff_indices c.1 hcn hv_max hvk3 i
    intro heq
    rcases hiff.mp heq.symm with h1 | h2
    · exact hki1 (by omega)
    · exact hki h2.symm
  obtain ⟨_, _, hsw_vp⟩ := swapCoronaSet_vertexPairs i hv_max hne_mo hvk3
  have hi_len1 : 4 < (vertexPairs c.1).length := by rw [length_vertexPairs, hm]; decide
  have hi_len2 : 4 + 1 < (vertexPairs c.1).length := by rw [length_vertexPairs, hm]; decide
  have hpi : ((c.1.vertex i.castSucc).x, (c.1.vertex i.castSucc).y) =
      (vertexPairs c.1)[4]'hi_len1 := by simp [vertexPairs, vertex_def, i]
  have hpi1 : ((c.1.vertex i.succ).x, (c.1.vertex i.succ).y) =
      (vertexPairs c.1)[4 + 1]'hi_len2 := by simp [vertexPairs, vertex_def, i]
  have hpx : (c.1.vertex i.castSucc).x = ((vertexPairs c.1)[4]'hi_len1).1 := congrArg Prod.fst hpi
  have hpy : (c.1.vertex i.castSucc).y = ((vertexPairs c.1)[4]'hi_len1).2 := congrArg Prod.snd hpi
  have hpx1 : (c.1.vertex i.succ).x = ((vertexPairs c.1)[4 + 1]'hi_len2).1 := congrArg Prod.fst hpi1
  have hpy1 : (c.1.vertex i.succ).y = ((vertexPairs c.1)[4 + 1]'hi_len2).2 := congrArg Prod.snd hpi1
  have hc'_sw : c'.1 = swapCoronaSet c.1 i v hv_max hne_mo := by
    apply eq_of_vertexPairs_eq
    change vertexPairs c'.1 = vertexPairs (swapCoronaSet c.1 i v hv_max hne_mo)
    rw [hvp', hsw_vp]
    have hsw_eq : ((vertexPairs c.1).take (i.1 + 1) ++
          [((c.1.vertex i.castSucc).x + (c.1.vertex i.succ).x,
            (c.1.vertex i.castSucc).y + (c.1.vertex i.succ).y)] ++
          (vertexPairs c.1).drop (i.1 + 1)).eraseIdx
            (if (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 < i.1 then
              (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 else (⟨3, hk3⟩ : Fin (c.1.m + 1)).1 + 1) =
        ((evalCodePath L).take (4 + 1) ++
          [(((evalCodePath L)[4]?.getD (0, 0)).1 + ((evalCodePath L)[4 + 1]?.getD (0, 0)).1,
            ((evalCodePath L)[4]?.getD (0, 0)).2 + ((evalCodePath L)[4 + 1]?.getD (0, 0)).2)] ++
          (evalCodePath L).drop (4 + 1)).eraseIdx 3 := by
      rw [hpx, hpy, hpx1, hpy1]
      have hg4 : (vertexPairs c.1)[4]'hi_len1 = (evalCodePath L)[4]?.getD (0, 0) := by
        rw [← hvp, List.getElem?_eq_getElem hi_len1]; rfl
      have hg5 : (vertexPairs c.1)[4 + 1]'hi_len2 = (evalCodePath L)[4 + 1]?.getD (0, 0) := by
        rw [← hvp, List.getElem?_eq_getElem hi_len2]; rfl
      rw [hg4, hg5, hvp]
      rfl
    rw [hsw_eq]
    have hdec : evalCodePath [[-1], [0, 1, 0]] =
        ((evalCodePath [[-1], [0, -1, 0]]).take (4 + 1) ++
          [(((evalCodePath [[-1], [0, -1, 0]])[4]?.getD (0, 0)).1 +
              ((evalCodePath [[-1], [0, -1, 0]])[4 + 1]?.getD (0, 0)).1,
            ((evalCodePath [[-1], [0, -1, 0]])[4]?.getD (0, 0)).2 +
              ((evalCodePath [[-1], [0, -1, 0]])[4 + 1]?.getD (0, 0)).2)] ++
          (evalCodePath [[-1], [0, -1, 0]]).drop (4 + 1)).eraseIdx 3 := by decide
    exact hdec
  have hi_not_op : i ∉ c.1.openEdges := by
    rw [← isOpenEdgeIdx_iff cDeg i]
    change isOpenEdgeIdx 7 (vertexPairs c.1) 4 = true → False
    rw [hvp]; decide
  have hv_cl : v ∈ c.1.closedMax := by
    obtain ⟨w, hw_cl, hwk⟩ := (isClosedMaxIdx_iff cDeg (k := ⟨3, hk3⟩)).mp (by
      change isClosedMaxIdx 7 (vertexPairs c.1) 3 = true
      rw [hvp]; decide)
    rwa [PosRatPair.toVertex_injective (hvk3.symm.trans hwk)]
  have hcoeff : FreeAbelianGroup.toFinsupp (coronaNOp (FreeAbelianGroup.of c)) c' = -1 := by
    rw [coronaNOp_coeff_swap c hcn i v hv_max hne_mo c' hc'_sw, ite_eq_right hi_not_op,
      ite_eq_left hv_cl]
    rfl
  have hne_diag : coronaNOp (FreeAbelianGroup.of c) ≠ eigenvalueE c.1 • FreeAbelianGroup.of c := by
    intro hdiag
    have h1 := congrArg (fun x ↦ FreeAbelianGroup.toFinsupp x c') hdiag
    rw [hcoeff, map_zsmul, FreeAbelianGroup.toFinsupp_of,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right hne_c, smul_zero] at h1
    omega
  exact ⟨hm, hm', hne_c, hcoeff, hne_diag⟩

end IdealSet

end Papers.arxiv_2105_14537

end
