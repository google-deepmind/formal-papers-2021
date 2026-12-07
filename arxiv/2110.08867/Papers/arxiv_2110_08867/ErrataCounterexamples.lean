module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva, "The Covering Dimension of
   the Sorgenfrey Plane", arXiv:2110.08867, https://arxiv.org/abs/2110.08867. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BernsteinPartition
public import Papers.arxiv_2110_08867.SorgenfreyPlaneDim

/-!
# Source Discrepancy Counterexamples for `arXiv:2110.08867v2`

This module formalizes compiling counterexamples and monotonicity witnesses addressing the
discrepancies recorded in `README.md#formalization-notes` for
`main.tex` (`arXiv:2110.08867v2`):

1. **Complementing $n + 1$ arbitrary disjoint Bernstein sets (`main.tex:181–183`)**:
   for $n = 1$, there exist $n + 1 = 2$ pairwise disjoint Bernstein sets
   $B_1, B_2 \subseteq \mathbb{R}$ whose complement $\mathbb{R} \setminus (B_1 \cup B_2)$ is empty
   and therefore not a Bernstein set.
2. **Monotonicity direction of the box exhaustion $B_i(k)$ (`main.tex:200`)**:
   `sorgenfreyBoxRadiusSet V B i` is monotone increasing ($B_i(m) \subseteq B_i(k)$ for $m \le k$),
   refuting the reversed display $B_i(k) \subset B_i(m)$ for $m \le k$ whenever
   $B_i(k) \setminus B_i(m)$ is nonempty.

## Main declarations

- `Papers.arxiv_2110_08867.exists_two_disjoint_bernstein_sets_compl_not_bernstein`:
  explicit $n = 1$ counterexample to `main.tex:181–183`.
- `Papers.arxiv_2110_08867.not_sorgenfreyBoxRadiusSet_antitone`:
  explicit counterexample showing `sorgenfreyBoxRadiusSet` is not antitone for $m < k$.

## Source correspondence

- Paper: `main.tex` (`arXiv:2110.08867v2`, lines 181–183 and 200).
- `main.tex:181–183`: `exists_two_disjoint_bernstein_sets_compl_not_bernstein`.
- `main.tex:200`: `not_sorgenfreyBoxRadiusSet_antitone`.

## Formalization notes

- `main.tex:181–183`: complementing $n + 1$ arbitrary disjoint Bernstein sets need not yield a
  Bernstein set when $n \ge 1$.
- `main.tex:200`: $B_i(k) \subset B_i(m)$ for $m \le k$ reverses the monotonicity direction used at
  `main.tex:219, 225`.
-/

public section

namespace Papers.arxiv_2110_08867

open Descriptive Function Set TopologicalSpace

/-- **Counterexample (`main.tex:181–183`)**: for $n = 1$, there exist $n + 1 = 2$ pairwise
disjoint Bernstein subsets $B_1, B_2 \subseteq \mathbb{R}$ whose complement
$\mathbb{R} \setminus (B_1 \cup B_2)$ is not a Bernstein set. -/
theorem exists_two_disjoint_bernstein_sets_compl_not_bernstein :
    ∃ B₁ B₂ : Set ℝ, IsBernsteinSet B₁ ∧ IsBernsteinSet B₂ ∧ Disjoint B₁ B₂ ∧
      ¬ IsBernsteinSet (Set.univ \ (B₁ ∪ B₂)) :=
  exists_two_disjoint_isBernsteinSet_sdiff_not_isBernsteinSet

/-- **Counterexample (`main.tex:200`)**: the box-radius exhaustion `sorgenfreyBoxRadiusSet` is
not antitone in `k`, even when `B` is a Bernstein partition of `ℝ` and `V` is a genuine open
shrinking of `sorgenfreyAntiDiagCover B` covering `S × S`: for `n = 0`, `m = 0 ≤ 1 = k`, and
`x ∈ B 0`, deleting the single point `(x + 3/4, -x)` from `U 1` yields an open shrinking `V`
covering `S × S` (as `(x + 3/4, -x)` is covered by `V 2 = U 2` via any `z ∈ B 1 ∩ (x, x + 3/4)`)
with `x ∈ B 0 1 \ B 0 0`, so `B 0 1 ⊈ B 0 0`. -/
theorem not_sorgenfreyBoxRadiusSet_antitone :
    ∃ (B : Fin 2 → Set ℝ) (V : Fin 3 → Set (SorgenfreyLine × SorgenfreyLine)),
      (∀ i, IsBernsteinSet (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ ∧
        (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ sorgenfreyAntiDiagCover B i) ∧
        (⋃ i, V i) = Set.univ ∧
        ¬ (sorgenfreyBoxRadiusSet V B 0 1 ⊆ sorgenfreyBoxRadiusSet V B 0 0) := by
  obtain ⟨B, hB_disj, hB_cov, hB⟩ := exists_fin_succ_partition_isBernsteinSet_real 0
  obtain ⟨x, -, hxB⟩ := (hB 0).inter_nonempty isClosed_univ Cardinal.not_countable_real
  let testPt : SorgenfreyLine × SorgenfreyLine :=
    (SorgenfreyLine.ofReal (x + 3 / 4), SorgenfreyLine.ofReal (-x))
  let V : Fin 3 → Set (SorgenfreyLine × SorgenfreyLine) :=
    fun i ↦ if i = 1 then sorgenfreyAntiDiagCover B 1 \ {testPt} else sorgenfreyAntiDiagCover B i
  have hVo : ∀ i, IsOpen (V i) := by
    intro i
    dsimp only [V]
    split_ifs
    · exact (isOpen_sorgenfreyAntiDiagCover B 1).sdiff isClosed_singleton
    · exact isOpen_sorgenfreyAntiDiagCover B i
  have hVU : ∀ i, V i ⊆ sorgenfreyAntiDiagCover B i := by
    intro i
    dsimp only [V]
    split_ifs with h1
    · exact h1 ▸ Set.sdiff_subset
    · exact Subset.rfl
  have htest_U2 : testPt ∈ sorgenfreyAntiDiagCover B (1 : Fin 2).succ := by
    have hne_meag : ¬ IsMeagre (B 1 ∩ Set.Ioo x (x + 3 / 4)) :=
      (hB 1).not_isMeagre_inter_Ioo (by linarith)
    have hne : (B 1 ∩ Set.Ioo x (x + 3 / 4)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hne_meag (hempty ▸ IsMeagre.empty)
    obtain ⟨z, hzB, hxz, hzu⟩ := hne
    rw [sorgenfreyAntiDiagCover_succ]
    refine Set.mem_biUnion hzB ⟨?_, ?_⟩
    · simp only [Set.mem_Ici]
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
    · simp only [Set.mem_Ici]
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
  have hV_cov : (⋃ i, V i) = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ ?_
    by_cases hp : p = testPt
    · subst hp
      refine Set.mem_iUnion.mpr ⟨(1 : Fin 2).succ, ?_⟩
      have hne1 : ((1 : Fin 2).succ : Fin 3) ≠ 1 := by decide
      simpa [V, hne1] using htest_U2
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
        (iUnion_sorgenfreyAntiDiagCover hB_cov ▸ Set.mem_univ p)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only [V]
      split_ifs with h1
      · exact ⟨h1 ▸ hi, hp⟩
      · exact hi
  refine ⟨B, V, hB, hB_disj, hB_cov, hVo, hVU, hV_cov, fun hanti ↦ ?_⟩
  have hV1 : V (0 : Fin 2).succ = sorgenfreyAntiDiagCover B (0 : Fin 2).succ \ {testPt} := rfl
  have hx1 : x ∈ sorgenfreyBoxRadiusSet V B 0 1 := by
    refine ⟨hxB, fun q hq ↦ ?_⟩
    rw [hV1]
    refine ⟨?_, ?_⟩
    · rw [sorgenfreyAntiDiagCover_succ]
      refine Set.mem_biUnion hxB ⟨?_, ?_⟩
      · simp only [Set.mem_Ici]
        exact hq.1.1
      · simp only [Set.mem_Ici]
        exact hq.2.1
    · intro hq_eq
      have hq_lt : q.1.toReal < x + 1 / ((1 : ℕ) + 1) := by
        simpa using SorgenfreyLine.toReal_lt_toReal.mpr hq.1.2
      rw [hq_eq] at hq_lt
      simp only [testPt, SorgenfreyLine.toReal_ofReal] at hq_lt
      norm_num at hq_lt
  have hx0 : x ∈ sorgenfreyBoxRadiusSet V B 0 0 := hanti hx1
  have htest_in : testPt ∈
      Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal (x + 1 / ((0 : ℕ) + 1))) ×ˢ
        Set.Ico (SorgenfreyLine.ofReal (-x)) (SorgenfreyLine.ofReal (-x + 1 / ((0 : ℕ) + 1))) := by
    refine ⟨⟨?_, ?_⟩, ⟨le_rfl, ?_⟩⟩
    · rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      norm_num
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      norm_num
  have htest_V1 := hx0.2 htest_in
  rw [hV1] at htest_V1
  exact htest_V1.2 rfl

end Papers.arxiv_2110_08867
