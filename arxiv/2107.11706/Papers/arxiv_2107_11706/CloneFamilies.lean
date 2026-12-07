module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2107_11706.Cloning

import Mathlib.Tactic.FinCases

/-!
# Clones of Complete Graphs, the Petersen Graph, and Random Graphs

This module formalizes the remaining cloning results from Section 4 ("Cloning and hypercubes") of
`arXiv:2107.11706v3` under standard Lean axioms:

1. **Complete-graph clones (Proposition 16)**: `totalDiffChromaticNumber_cloneGraph_top_le` and
   `totalDiffChromaticNumber_cloneGraph_completeGraph_le` ($\chi_{td}(\mathrm{cl}(K_n)) \le
   2 \chi_{td}(K_n)$ for $n \ge 3$), exact evaluation
   `totalDiffChromaticNumber_cloneGraph_completeGraph_three` ($\chi_{td}(\mathrm{cl}(K_3)) = 7$),
   and `completeClonePaperFormulaThree` / `hasLabelDouble_completeClonePaperFormulaThree` witnessing
   the $4 = 2 \cdot 2$ double in the shifted-row formula at $n = 3$.
2. **Petersen graph and its clone**: `petersenGraphIsoKneser`,
   `totalDiffChromaticNumber_petersenGraph`, `totalDiffChromaticNumber_cloneGraph_petersenGraph`,
   and `totalDiffChromaticNumber_cloneGraph_kneserGraph_fin_five_two`
   ($\chi_{td}(\mathrm{cl}(\mathrm{Petersen})) = \chi_{td}(\mathrm{Petersen}) = 10$).
3. **Erdős–Rényi cloning conjecture (Conjecture 17)**: `ErdosRenyiCloningProperty`,
   `ErdosRenyiCloningConjecture` on `SimpleGraph.binomialRandom`, and the $p = 0$ boundary
   refutation `not_erdosRenyiCloningProperty_zero` for $\varepsilon < 2$.

## Source correspondence

Corresponds to Section 4 ("Cloning and hypercubes", lines 1178–1194 and 1213) of
`arXiv:2107.11706v3` (`main.tex`):
- Proposition 16 (lines 1178–1187): `totalDiffChromaticNumber_cloneGraph_top_le`,
  `totalDiffChromaticNumber_cloneGraph_completeGraph_le`,
  `totalDiffChromaticNumber_cloneGraph_completeGraph_three`, `completeClonePaperFormulaThree`,
  `completeClonePaperFormulaThree_def`, `completeClonePaperFormulaThree_false`,
  `completeClonePaperFormulaThree_true`, `hasLabelDouble_completeClonePaperFormulaThree`.
- Line 1213: `petersenGraphIsoKneser`, `petersenGraphIsoKneser_apply_val`,
  `totalDiffChromaticNumber_cloneGraph_petersenGraph`, `totalDiffChromaticNumber_petersenGraph`,
  `totalDiffChromaticNumber_cloneGraph_kneserGraph_fin_five_two`.
- Conjecture 17 (lines 1190–1194): `ErdosRenyiCloningProperty`, `erdosRenyiCloningProperty_def`,
  `erdosRenyiCloningProperty_iff`, `ErdosRenyiCloningConjecture`,
  `erdosRenyiCloningConjecture_def`, `not_erdosRenyiCloningProperty_zero`.

## Formalization Notes

- **Complete-graph clone formula at $n = 3$ (lines 1178–1187)**: Applying the shifted-row
  formula to $\{1, 3, 4\}$ assigns $4$ to $(2, \mathrm{false})$ and $2$ to $(2, \mathrm{true})$,
  giving the double $4 = 2 \cdot 2$ witnessed by `hasLabelDouble_completeClonePaperFormulaThree`.
  The bound $\chi_{td}(\mathrm{cl}(K_3)) \le 2 \chi_{td}(K_3)$ remains true via
  $\chi_{td}(\mathrm{cl}(K_3)) = 7 \le 8$.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Complete-Graph Clones and the `n = 3` Formula Double Witness -/

section CompleteGraphClone

private def cloneK3Witness (p : Fin 3 × Bool) : ℕ :=
  if p.2 then ![6, 2, 5] p.1 else ![1, 3, 7] p.1

private lemma hasTotalDiffLabeling_clone_k3 :
    HasTotalDiffLabeling (cloneGraph (completeGraph (Fin 3))) 7 := by
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨cloneK3Witness, isTotalDiffVertexLabeling_iff_dist_ne.mpr ⟨?_, ?_, ?_⟩⟩
  · intro ⟨i, b⟩; cases b <;> fin_cases i <;> decide
  · intro ⟨i, bi⟩ ⟨j, bj⟩ hadj; rw [cloneGraph_adj] at hadj
    fin_cases i <;> fin_cases j <;> cases bi <;> cases bj <;> revert hadj <;> decide
  · intro ⟨i, bi⟩ ⟨j, bj⟩ ⟨k, bk⟩ h1 h2 hne; rw [cloneGraph_adj] at h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      cases bi <;> cases bj <;> cases bk <;> revert h1 h2 hne <;> decide

/-- For every finite vertex type `V` with `3 ≤ Fintype.card V`, cloning a complete graph satisfies
`totalDiffChromaticNumber (cloneGraph (⊤ : SimpleGraph V)) ≤
2 * totalDiffChromaticNumber (⊤ : SimpleGraph V)`. -/
theorem totalDiffChromaticNumber_cloneGraph_top_le {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    totalDiffChromaticNumber (cloneGraph (⊤ : SimpleGraph V)) ≤
      2 * totalDiffChromaticNumber (⊤ : SimpleGraph V) := by
  classical
  rcases eq_or_lt_of_le hV with hcard3 | hcard4
  · let e : Fin 3 ≃ V := (Fin.castOrderIso hcard3).toEquiv.trans (Fintype.equivFin V).symm
    let iso : cloneGraph (completeGraph (Fin 3)) ≃g cloneGraph (⊤ : SimpleGraph V) :=
      { toEquiv := e.prodCongr (Equiv.refl Bool)
        map_rel_iff' := fun {p q} ↦ by simp [cloneGraph_adj] }
    calc totalDiffChromaticNumber (cloneGraph (⊤ : SimpleGraph V))
        = totalDiffChromaticNumber (cloneGraph (completeGraph (Fin 3))) :=
          (totalDiffChromaticNumber_eq_of_iso iso).symm
      _ ≤ (7 : ℕ∞) := totalDiffChromaticNumber_le_coe_iff.mpr hasTotalDiffLabeling_clone_k3
      _ ≤ 2 * (4 : ℕ∞) := by decide
      _ = 2 * totalDiffChromaticNumber (⊤ : SimpleGraph V) := by
          rw [totalDiffChromaticNumber_top, ← hcard3, minWellSpacedMax_three]; rfl
  · obtain ⟨R, hR_mem⟩ := minWellSpacedRows_nonempty (Fintype.card V)
    obtain ⟨hwsr, hcard, hle⟩ := mem_minWellSpacedRows.mp hR_mem
    let M := minWellSpacedMax (Fintype.card V)
    have hM8 : 8 ≤ M :=
      minWellSpacedMax_four ▸ strictMono_minWellSpacedMax.monotone (by omega : 4 ≤ Fintype.card V)
    let c := if 2 ∉ R then 2 else 1
    have hc_notMem : c ∉ R := by
      dsimp [c]; split_ifs with h2
      · exact fun h1 ↦ hwsr.not_mem_one_and_two ⟨h1, h2⟩
      · exact h2
    have hc_le : 1 ≤ c ∧ c ≤ 2 := by dsimp [c]; split_ifs <;> omega
    let eqV : V ≃ R := (Fintype.equivFin V).trans (R.equivFinOfCardEq hcard).symm
    let f : V → ℕ := fun v ↦ (eqV v).1
    have hf_inj : Function.Injective f := fun _ _ h ↦ eqV.injective (Subtype.ext h)
    have hf_mem : ∀ v, f v ∈ R := fun v ↦ (eqV v).2
    have hf_bounds : ∀ v, 1 ≤ f v ∧ f v ≤ M := fun v ↦ ⟨hwsr.one_le (hf_mem v), hle _ (hf_mem v)⟩
    let g : V × Bool → ℕ := fun p ↦ if p.2 then (if f p.1 = M then c else f p.1 + M) else f p.1
    have hg_inj : Function.Injective g := by
      rintro ⟨u, bu⟩ ⟨v, bv⟩ heq
      have hu := hf_bounds u; have hv := hf_bounds v
      cases bu <;> cases bv <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
      · exact Prod.ext (hf_inj heq) rfl
      · by_cases hfv : f v = M <;> simp only [hfv, ↓reduceIte] at heq
        · exact False.elim (hc_notMem (heq ▸ hf_mem u))
        · omega
      · by_cases hfu : f u = M <;> simp only [hfu, ↓reduceIte] at heq
        · exact False.elim (hc_notMem (heq.symm ▸ hf_mem v))
        · omega
      · by_cases hfu : f u = M <;> by_cases hfv : f v = M <;>
          simp only [hfu, hfv, ↓reduceIte] at heq
        · exact Prod.ext (hf_inj (hfu.trans hfv.symm)) rfl
        · omega
        · omega
        · exact Prod.ext (hf_inj (Nat.add_right_cancel heq)) rfl
    have hg_tdl : IsTotalDiffVertexLabeling (cloneGraph (⊤ : SimpleGraph V)) (2 * M) g := by
      rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
        hasLabelStaircase_iff]
      refine ⟨fun ⟨v, b⟩ ↦ ?_, fun p q hadj heq ↦ hadj.ne (hg_inj heq), ?_, ?_, ?_⟩
      · have hv := hf_bounds v
        cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte]
        · exact Set.mem_Icc.mpr (by omega)
        · by_cases hfv : f v = M <;> simp only [hfv, ↓reduceIte] <;>
            exact Set.mem_Icc.mpr (by omega)
      · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, hadj, heq⟩
        have hu := hf_bounds u; have hv := hf_bounds v; rw [cloneGraph_adj] at hadj
        rcases hadj with ⟨hbeq, hadjG⟩ | ⟨rfl, hbne⟩
        · dsimp at hbeq hadjG; subst hbeq
          have hne_uv : f u ≠ f v := fun h ↦ hadjG.ne (hf_inj h)
          cases bu <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hwsr.ne_two_mul (hf_mem u) (hf_mem v) heq
          · by_cases hfu : f u = M <;> by_cases hfv : f v = M <;>
              simp only [hfu, hfv, ↓reduceIte] at heq <;> omega
        · dsimp at hbne
          cases bu <;> cases bv <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hbne rfl
          · by_cases hfv : f u = M <;> simp only [hfv, ↓reduceIte] at heq <;> omega
          · by_cases hfu : f u = M <;> simp only [hfu, ↓reduceIte] at heq <;> omega
          · exact hbne rfl
      · rintro ⟨p, q, r, _, _, hne, heq⟩; exact hne (hg_inj heq)
      · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨w, bw⟩, h1, h2, hne_uw, heq⟩
        have hu := hf_bounds u; have hv := hf_bounds v; have hw := hf_bounds w
        rw [cloneGraph_adj] at h1 h2
        rcases h1 with ⟨hb1, hg1⟩ | ⟨huv, hb1⟩ <;> rcases h2 with ⟨hb2, hg2⟩ | ⟨hvw, hb2⟩
        · dsimp at hb1 hb2 hg1 hg2; subst hb1; subst hb2
          have hfu_ne_w : f u ≠ f w := fun h ↦ hne_uw (Prod.ext (hf_inj h) rfl)
          have hfu_ne_v : f u ≠ f v := fun h ↦ hg1.ne (hf_inj h)
          cases bu <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hfu_ne_v (hwsr.threeAPFree (hf_mem u) (hf_mem v) (hf_mem w) (by omega))
          · by_cases hfu : f u = M <;> by_cases hfv : f v = M <;> by_cases hfw : f w = M <;>
              simp only [hfu, hfv, hfw, ↓reduceIte] at heq
            · exact hfu_ne_w (by omega)
            · omega
            · omega
            · have hfw_lt : f w < M := lt_of_le_of_ne hw.2 hfw; omega
            · omega
            · omega
            · have hfu_lt : f u < M := lt_of_le_of_ne hu.2 hfu; omega
            · exact hfu_ne_v (hwsr.threeAPFree (hf_mem u) (hf_mem v) (hf_mem w) (by omega))
        · dsimp at hb1 hvw hb2; subst hb1; subst hvw
          have hfu_ne_v : f u ≠ f v := fun h ↦ hg1.ne (hf_inj h)
          cases bu <;> cases bw <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hb2 rfl
          · by_cases hfv : f v = M <;> simp only [hfv, ↓reduceIte] at heq <;> omega
          · by_cases hfu : f u = M <;> by_cases hfv : f v = M <;>
              simp only [hfu, hfv, ↓reduceIte] at heq <;> omega
          · exact hb2 rfl
        · dsimp at huv hb1 hb2; subst huv; subst hb2
          have hfv_ne_w : f u ≠ f w := fun h ↦ hg2.ne (hf_inj h)
          cases bu <;> cases bv <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hb1 rfl
          · by_cases hfu : f u = M <;> by_cases hfw : f w = M <;>
              simp only [hfu, hfw, ↓reduceIte] at heq <;> omega
          · by_cases hfu : f u = M <;> simp only [hfu, ↓reduceIte] at heq <;> omega
          · exact hb1 rfl
        · dsimp at huv hvw hb1 hb2; subst huv; subst hvw
          exact hne_uw (Prod.ext rfl (by cases bu <;> cases bv <;> cases bw <;> simp_all))
    calc totalDiffChromaticNumber (cloneGraph (⊤ : SimpleGraph V))
        ≤ ((2 * M : ℕ) : ℕ∞) := totalDiffChromaticNumber_le_coe_iff.mpr
          (hasTotalDiffLabeling_iff_vertex.mpr ⟨g, hg_tdl⟩)
      _ = 2 * (minWellSpacedMax (Fintype.card V) : ℕ∞) := by push_cast; rfl
      _ = 2 * totalDiffChromaticNumber (⊤ : SimpleGraph V) := by rw [totalDiffChromaticNumber_top]

/-- For every `n ≥ 3`, `totalDiffChromaticNumber (cloneGraph (completeGraph (Fin n))) ≤
2 * totalDiffChromaticNumber (completeGraph (Fin n))`. -/
theorem totalDiffChromaticNumber_cloneGraph_completeGraph_le {n : ℕ} (hn : 3 ≤ n) :
    totalDiffChromaticNumber (cloneGraph (completeGraph (Fin n))) ≤
      2 * totalDiffChromaticNumber (completeGraph (Fin n)) := by
  simpa using totalDiffChromaticNumber_cloneGraph_top_le (V := Fin n) (by simpa using hn)

/-- Exact value $\chi_{td}(\mathrm{cl}(K_3)) = 7$. -/
theorem totalDiffChromaticNumber_cloneGraph_completeGraph_three :
    totalDiffChromaticNumber (cloneGraph (completeGraph (Fin 3))) = 7 := by
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr hasTotalDiffLabeling_clone_k3
  · refine seven_le_totalDiffChromaticNumber_of_isRegularOfDegree_three fun ⟨i, b⟩ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    have hsub : (cloneGraph (completeGraph (Fin 3))).neighborFinset (i, b) =
        Finset.univ.filter fun q : Fin 3 × Bool ↦
          (b = q.2 ∧ i ≠ q.1) ∨ (i = q.1 ∧ b ≠ q.2) := by
      ext q; simp [cloneGraph_adj]
    rw [hsub]; fin_cases i <;> cases b <;> decide

/-- Vertex labeling of `cloneGraph (completeGraph (Fin 3))` produced by applying the shifted
well-spaced row formula to `{1, 3, 4}` (`(1, 3, 4)` and `(5, 7, 2)`). -/
def completeClonePaperFormulaThree (p : Fin 3 × Bool) : ℕ :=
  if p.2 then ![5, 7, 2] p.1 else ![1, 3, 4] p.1

/-- Definitional expansion of `completeClonePaperFormulaThree`. -/
lemma completeClonePaperFormulaThree_def (p : Fin 3 × Bool) :
    completeClonePaperFormulaThree p =
      if p.2 then ![5, 7, 2] p.1 else ![1, 3, 4] p.1 := by
  rw [completeClonePaperFormulaThree]

@[simp, grind =]
theorem completeClonePaperFormulaThree_false (i : Fin 3) :
    completeClonePaperFormulaThree (i, false) = ![1, 3, 4] i := by
  rw [completeClonePaperFormulaThree_def]; rfl

@[simp, grind =]
theorem completeClonePaperFormulaThree_true (i : Fin 3) :
    completeClonePaperFormulaThree (i, true) = ![5, 7, 2] i := by
  rw [completeClonePaperFormulaThree_def]; rfl

/-- The formula `completeClonePaperFormulaThree` has the label double `4 = 2 * 2` across the
spoke edge `(2, false) -- (2, true)`. -/
theorem hasLabelDouble_completeClonePaperFormulaThree :
    HasLabelDouble (cloneGraph (completeGraph (Fin 3))) completeClonePaperFormulaThree :=
  hasLabelDouble_iff.mpr
    ⟨(2, false), (2, true), (cloneGraph_adj _ _ _).mpr (Or.inr ⟨rfl, by decide⟩), by simp⟩

end CompleteGraphClone

/-! ### 2. Petersen Graph and Its Clone -/

section PetersenClone

private def pairOk (a b : ℕ) : Bool := a != b && a != 2 * b && b != 2 * a

private lemma pairOk_iff {a b : ℕ} :
    pairOk a b = true ↔ a ≠ b ∧ a ≠ 2 * b ∧ b ≠ 2 * a := by
  simp only [pairOk, Bool.and_eq_true, bne_iff_ne, and_assoc]

private def petersenToKneser (p : Fin 5 × Bool) : {s : Finset (Fin 5) // s.card = 2} :=
  if p.2 then ⟨{p.1 + 2, p.1 + 3}, Finset.card_pair (by revert p; decide)⟩
  else ⟨{p.1 + 1, p.1 + 4}, Finset.card_pair (by revert p; decide)⟩

private def kneserToPetersen (s : {s : Finset (Fin 5) // s.card = 2}) : Fin 5 × Bool :=
  let i : Fin 5 := 3 * s.1.sum id; (i, decide (i + 2 ∈ s.1))

/-- Explicit graph isomorphism `petersenGraph ≃g kneserGraph (Fin 5) 2`. -/
def petersenGraphIsoKneser : petersenGraph ≃g kneserGraph (Fin 5) 2 where
  toFun := petersenToKneser
  invFun := kneserToPetersen
  left_inv p := by rcases p with ⟨i, b⟩; cases b <;> fin_cases i <;> decide
  right_inv s := by
    rcases s with ⟨s, hs⟩; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    apply Subtype.ext; revert a b hab; decide
  map_rel_iff' {p q} := by
    change (kneserGraph (Fin 5) 2).Adj (petersenToKneser p) (petersenToKneser q) ↔
      petersenGraph.Adj p q
    revert p q; decide

@[simp, grind =]
theorem petersenGraphIsoKneser_apply_val (p : Fin 5 × Bool) :
    (petersenGraphIsoKneser p).1 =
      if p.2 then {p.1 + 2, p.1 + 3} else {p.1 + 1, p.1 + 4} := by
  change (petersenToKneser p).1 = _; rcases p with ⟨i, b⟩; cases b <;> simp [petersenToKneser]

private def petersenMid (x y : Fin 5 × Bool) : Fin 5 × Bool :=
  let cands := (List.finRange 5).flatMap fun i ↦ [(i, false), (i, true)]
  (cands.find? fun z ↦ decide (petersenGraph.Adj x z ∧ petersenGraph.Adj z y)).getD (0, false)

private lemma petersenGraph_ediam_le_two : petersenGraph.ediam ≤ 2 := by
  have hwalk : ∀ x y : Fin 5 × Bool, x = y ∨ petersenGraph.Adj x y ∨
      (petersenGraph.Adj x (petersenMid x y) ∧ petersenGraph.Adj (petersenMid x y) y) := by
    decide
  refine ediam_le_of_edist_le fun x y ↦ ?_
  rcases hwalk x y with rfl | hadj | ⟨h1, h2⟩
  · simp
  · exact (Walk.cons hadj .nil).edist_le.trans (by simp)
  · exact (Walk.cons h1 (.cons h2 .nil)).edist_le

private def kneserFiveTwoLabel (p : {s : Finset (Fin 5) // s.card = 2} × Bool) : ℕ :=
  let idx :=
    if (0 : Fin 5) ∈ p.1.1 then
      if (1 : Fin 5) ∈ p.1.1 then 0 else if 2 ∈ p.1.1 then 1 else if 3 ∈ p.1.1 then 2 else 3
    else if (1 : Fin 5) ∈ p.1.1 then
      if (2 : Fin 5) ∈ p.1.1 then 4 else if 3 ∈ p.1.1 then 5 else 6
    else if (2 : Fin 5) ∈ p.1.1 then if (3 : Fin 5) ∈ p.1.1 then 7 else 8 else 9
  if p.2 then #[9, 7, 10, 5, 2, 1, 4, 3, 8, 6].getD idx 0
  else #[1, 2, 3, 4, 7, 6, 9, 10, 5, 8].getD idx 0

private def petCloneNbr (p : (Fin 5 × Bool) × Bool) (k : Fin 4) : (Fin 5 × Bool) × Bool :=
  match k with
  | 0 => ((p.1.1 + if p.1.2 then 2 else 1, p.1.2), p.2)
  | 1 => ((p.1.1 + if p.1.2 then 3 else 4, p.1.2), p.2)
  | 2 => ((p.1.1, !p.1.2), p.2)
  | 3 => (p.1, !p.2)

private lemma cloneGraph_petersenGraph_adj_iff (p q : (Fin 5 × Bool) × Bool) :
    (cloneGraph petersenGraph).Adj p q ↔ ∃ k : Fin 4, q = petCloneNbr p k := by
  rcases p with ⟨⟨i, b₁⟩, b₂⟩; rcases q with ⟨⟨j, c₁⟩, c₂⟩
  rw [cloneGraph_adj, petersenGraph_adj]
  cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> revert i j <;> decide

private lemma isTotalDiffVertexLabeling_clone_petersen :
    IsTotalDiffVertexLabeling (cloneGraph petersenGraph) 10
      (fun p ↦ kneserFiveTwoLabel (petersenGraphIsoKneser p.1, p.2)) := by
  let f : (Fin 5 × Bool) × Bool → ℕ :=
    fun p ↦ kneserFiveTwoLabel (petersenGraphIsoKneser p.1, p.2)
  have hIcc : ∀ p : (Fin 5 × Bool) × Bool, 1 ≤ f p ∧ f p ≤ 10 := by decide
  have hAdj : ∀ (p : (Fin 5 × Bool) × Bool) (k : Fin 4),
      pairOk (f p) (f (petCloneNbr p k)) = true := by decide
  have hTri : ∀ (p : (Fin 5 × Bool) × Bool) (k₁ k₂ : Fin 4), k₁ < k₂ →
      f (petCloneNbr p k₁) ≠ f (petCloneNbr p k₂) ∧
        f (petCloneNbr p k₁) + f (petCloneNbr p k₂) ≠ 2 * f p := fun p k₁ k₂ hlt ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> revert p hlt <;> decide
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun p ↦ Set.mem_Icc.mpr (hIcc p), fun p q hadj ↦ ?_, fun p q r h1 h2 hne hdist ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (cloneGraph_petersenGraph_adj_iff p q).mp hadj
    exact pairOk_iff.mp (hAdj p k)
  · obtain ⟨k₁, rfl⟩ := (cloneGraph_petersenGraph_adj_iff q p).mp h1.symm
    obtain ⟨k₂, rfl⟩ := (cloneGraph_petersenGraph_adj_iff q r).mp h2
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (congrArg (petCloneNbr q) h)
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · obtain ⟨h1, h2⟩ := hTri q k₁ k₂ hlt
      change (f (petCloneNbr q k₁) - f q) + (f q - f (petCloneNbr q k₁)) =
        (f q - f (petCloneNbr q k₂)) + (f (petCloneNbr q k₂) - f q) at hdist
      omega
    · obtain ⟨h1, h2⟩ := hTri q k₂ k₁ hgt
      change (f (petCloneNbr q k₁) - f q) + (f q - f (petCloneNbr q k₁)) =
        (f q - f (petCloneNbr q k₂)) + (f (petCloneNbr q k₂) - f q) at hdist
      omega

/-- Exact value $\chi_{td}(\mathrm{cl}(\mathrm{Petersen})) = 10$. -/
theorem totalDiffChromaticNumber_cloneGraph_petersenGraph :
    totalDiffChromaticNumber (cloneGraph petersenGraph) = 10 := by
  have h10 : (10 : ℕ∞) ≤ totalDiffChromaticNumber petersenGraph := by
    simpa using card_le_totalDiffChromaticNumber_of_ediam_le_two petersenGraph_ediam_le_two
  refine le_antisymm ?_ (h10.trans (totalDiffChromaticNumber_le_cloneGraph petersenGraph))
  exact totalDiffChromaticNumber_le_coe_iff.mpr
    (hasTotalDiffLabeling_iff_vertex.mpr ⟨_, isTotalDiffVertexLabeling_clone_petersen⟩)

/-- Exact value $\chi_{td}(\mathrm{Petersen}) = 10$. -/
theorem totalDiffChromaticNumber_petersenGraph :
    totalDiffChromaticNumber petersenGraph = 10 := by
  have h10 : (10 : ℕ∞) ≤ totalDiffChromaticNumber petersenGraph := by
    simpa using card_le_totalDiffChromaticNumber_of_ediam_le_two petersenGraph_ediam_le_two
  exact le_antisymm
    ((totalDiffChromaticNumber_le_cloneGraph petersenGraph).trans_eq
      totalDiffChromaticNumber_cloneGraph_petersenGraph)
    h10

/-- Exact value $\chi_{td}(\mathrm{cl}(\mathrm{KG}(5, 2))) = 10$. -/
theorem totalDiffChromaticNumber_cloneGraph_kneserGraph_fin_five_two :
    totalDiffChromaticNumber (cloneGraph (kneserGraph (Fin 5) 2)) = 10 := by
  let iso : cloneGraph petersenGraph ≃g cloneGraph (kneserGraph (Fin 5) 2) :=
    { toEquiv := petersenGraphIsoKneser.toEquiv.prodCongr (Equiv.refl Bool)
      map_rel_iff' := fun {p q} ↦ by
        change (cloneGraph (kneserGraph (Fin 5) 2)).Adj
            (petersenGraphIsoKneser p.1, p.2) (petersenGraphIsoKneser q.1, q.2) ↔
          (cloneGraph petersenGraph).Adj p q
        simp only [cloneGraph_adj, RelIso.map_rel_iff, petersenGraphIsoKneser.injective.eq_iff] }
  rw [← totalDiffChromaticNumber_eq_of_iso iso]
  exact totalDiffChromaticNumber_cloneGraph_petersenGraph

end PetersenClone

/-! ### 3. Erdős–Rényi Cloning Conjecture and `p = 0` Boundary -/

section RandomGraphConjecture

/-- `ErdosRenyiCloningProperty p ε` asserts that the `binomialRandom (Fin n) p`-probability of
`χ_td(cl(G)) ≤ (1 + ε) χ_td(G)` tends to `1` as `n → ∞`. -/
def ErdosRenyiCloningProperty (p : unitInterval) (ε : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
          (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)})
    Filter.atTop (nhds 1)

/-- Definitional expansion of `ErdosRenyiCloningProperty`. -/
lemma erdosRenyiCloningProperty_def (p : unitInterval) (ε : ℝ) :
    ErdosRenyiCloningProperty p ε =
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
              (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)})
        Filter.atTop (nhds 1) := by rw [ErdosRenyiCloningProperty]

@[simp, grind =]
theorem erdosRenyiCloningProperty_iff (p : unitInterval) (ε : ℝ) :
    ErdosRenyiCloningProperty p ε ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
              (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)})
        Filter.atTop (nhds 1) := Iff.rfl

/-- Random-graph cloning conjecture: `ErdosRenyiCloningProperty p ε` holds for `0 < p < 1` and
`0 < ε`. -/
def ErdosRenyiCloningConjecture : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ ε : ℝ, 0 < ε →
    ErdosRenyiCloningProperty p ε

/-- Definitional expansion of `ErdosRenyiCloningConjecture`. -/
lemma erdosRenyiCloningConjecture_def :
    ErdosRenyiCloningConjecture =
      (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ ε : ℝ, 0 < ε →
        ErdosRenyiCloningProperty p ε) := by rw [ErdosRenyiCloningConjecture]

/-- Boundary sharpness at `p = 0`: `ErdosRenyiCloningProperty 0 ε` fails whenever `ε < 2`. -/
theorem not_erdosRenyiCloningProperty_zero {ε : ℝ} (hε : ε < 2) :
    ¬ ErdosRenyiCloningProperty 0 ε := by
  intro hprop; rw [erdosRenyiCloningProperty_iff] at hprop
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.binomialRandom (Fin n) 0).real
        {G : SimpleGraph (Fin n) |
          ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
            (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)} = 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hbot : totalDiffChromaticNumber (⊥ : SimpleGraph (Fin n)) = 1 :=
      totalDiffChromaticNumber_bot
    let emb : completeGraph (Fin 2) ↪g cloneGraph (⊥ : SimpleGraph (Fin n)) :=
      { toFun := fun i ↦ (⟨0, hn⟩, i == 1)
        inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
        map_rel_iff' := fun {i j} ↦ by
          change (cloneGraph (⊥ : SimpleGraph (Fin n))).Adj
              (⟨0, hn⟩, i == 1) (⟨0, hn⟩, j == 1) ↔
            (completeGraph (Fin 2)).Adj i j
          rw [cloneGraph_adj]
          fin_cases i <;> fin_cases j <;> simp [completeGraph] }
    have hcl_ge : (3 : ℕ∞) ≤ totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph (Fin n))) := by
      rw [← totalDiffChromaticNumber_completeGraph_fin_two]
      exact totalDiffChromaticNumber_le_of_embedding emb
    have hcl_le : totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph (Fin n))) ≤ 3 :=
      (totalDiffChromaticNumber_cloneGraph_le _).trans_eq (by rw [hbot]; norm_num)
    have hcl : totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph (Fin n))) = 3 :=
      le_antisymm hcl_le hcl_ge
    have hnot : (⊥ : SimpleGraph (Fin n)) ∉
        {G : SimpleGraph (Fin n) |
          ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
            (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)} := by
      simp only [Set.mem_ofPred_eq, hcl, hbot]; norm_num; linarith
    have hmeas_bot : MeasurableSet ({(⊥ : SimpleGraph (Fin n))} : Set (SimpleGraph (Fin n))) := by
      have heq : ({(⊥ : SimpleGraph (Fin n))} : Set (SimpleGraph (Fin n))) =
          ⋂ (u : Fin n) (v : Fin n), {G : SimpleGraph (Fin n) | ¬ G.Adj u v} := by
        ext G; simp [eq_bot_iff_forall_not_adj]
      rw [heq]; refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
      convert (MeasurableSet.singleton True).compl.preimage
        ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp measurable_adj)) using 1
      ext G; simp
    rw [SimpleGraph.binomialRandom_zero, MeasureTheory.Measure.real_def]
    have hzero : MeasureTheory.Measure.dirac (⊥ : SimpleGraph (Fin n))
        {G : SimpleGraph (Fin n) |
          ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
            (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)} = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc MeasureTheory.Measure.dirac (⊥ : SimpleGraph (Fin n)) _
          ≤ MeasureTheory.Measure.dirac (⊥ : SimpleGraph (Fin n))
              ({(⊥ : SimpleGraph (Fin n))}ᶜ) :=
            MeasureTheory.measure_mono (Set.subset_compl_singleton_iff.mpr hnot)
        _ = 0 := by rw [MeasureTheory.Measure.dirac_apply' _ hmeas_bot.compl]; simp
    simp [hzero]
  have hlim0 : Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) 0).real
        {G : SimpleGraph (Fin n) |
          ((totalDiffChromaticNumber (cloneGraph G)).toNat : ℝ) ≤
            (1 + ε) * ((totalDiffChromaticNumber G).toNat : ℝ)})
      Filter.atTop (nhds 0) := tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact zero_ne_one (tendsto_nhds_unique hlim0 hprop)

end RandomGraphConjecture

end Papers.arxiv_2107_11706

end
