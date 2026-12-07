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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2107_11706.StarElimination

import Mathlib.Tactic.FinCases

/-!
# Exact Total Difference Chromatic Numbers of Small Hypercubes `Q_0, ..., Q_4`

This module establishes the exact values $\chi_{td}(Q_0) = 1$, $\chi_{td}(Q_1) = 3$,
$\chi_{td}(Q_2) = 5$, $\chi_{td}(Q_3) = 7$, and $\chi_{td}(Q_4) = 9$ stated at the beginning of
Section 4 ("Cloning and hypercubes") of `arXiv:2107.11706v3`, under standard Lean axioms
($\chi_{td}(Q_5) = 10$ lives in `Papers.arxiv_2107_11706.HypercubeFive`):

- `Q_0, Q_1`: immediate reductions to `⊥` and `K_2`.
- `Q_2`: explicit $5$-labeling witness plus diameter-`2` surjectivity elimination of $4$ labels.
- `Q_3`: explicit $7$-labeling witness matching the degree-`3` star-elimination lower bound `7`.
- `Q_4`: explicit $9$-labeling witness plus star-elimination exclusion of label `4` and
  exhaustive local extension elimination of `8`-labelings via Hamming-parity antipodal collapse.

## Source correspondence

Corresponds to Section 4 ("Cloning and hypercubes", lines 1134–1137) of `arXiv:2107.11706v3`
(`main.tex`):
- `totalDiffChromaticNumber_hypercubeGraph_zero` through
  `totalDiffChromaticNumber_hypercubeGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Local Star-Compatibility Checks and Hypercube Coordinate Helpers -/

section Helpers

private def pairOk (a b : ℕ) : Bool := a != b && a != 2 * b && b != 2 * a

private def ok2 (c a b : ℕ) : Bool :=
  pairOk c a && pairOk c b && a != b && a + b != 2 * c

private def ok4 (c a₁ a₂ a₃ a₄ : ℕ) : Bool :=
  ok2 c a₁ a₂ && ok2 c a₁ a₃ && ok2 c a₁ a₄ && ok2 c a₂ a₃ && ok2 c a₂ a₄ && ok2 c a₃ a₄

private lemma pairOk_iff {a b : ℕ} :
    pairOk a b = true ↔ a ≠ b ∧ a ≠ 2 * b ∧ b ≠ 2 * a := by
  simp only [pairOk, Bool.and_eq_true, bne_iff_ne, and_assoc]

private lemma ok2_iff {c a b : ℕ} :
    ok2 c a b = true ↔
      (c ≠ a ∧ c ≠ 2 * a ∧ a ≠ 2 * c) ∧ (c ≠ b ∧ c ≠ 2 * b ∧ b ≠ 2 * c) ∧
      a ≠ b ∧ a + b ≠ 2 * c := by
  simp only [ok2, pairOk, Bool.and_eq_true, bne_iff_ne]; tauto

private lemma isTotalDiffVertexLabeling_of_ok2 {d k : ℕ} {f : (Fin d → Bool) → ℕ}
    (hf : IsTotalDiffVertexLabeling (hypercubeGraph d) k f) (v : Fin d → Bool) {i j : Fin d}
    (hij : i ≠ j) :
    ok2 (f v) (f (Function.update v i (!v i))) (f (Function.update v j (!v j))) = true := by
  obtain ⟨-, hne, hnd, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
  rw [hasLabelDouble_iff] at hnd; rw [hasLabelSandwich_iff] at hns
  rw [hasLabelStaircase_iff] at hnst
  have h1 : (hypercubeGraph d).Adj v (Function.update v i (!v i)) :=
    hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩
  have h2 : (hypercubeGraph d).Adj v (Function.update v j (!v j)) :=
    hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩
  have hne_u : Function.update v i (!v i) ≠ Function.update v j (!v j) := fun h ↦ by
    have hv := congrFun h i; simp [Function.update_of_ne hij] at hv
  rw [ok2_iff]
  exact ⟨⟨hne h1, fun h ↦ hnd ⟨v, _, h1, h⟩, fun h ↦ hnd ⟨_, v, h1.symm, h⟩⟩,
    ⟨hne h2, fun h ↦ hnd ⟨v, _, h2, h⟩, fun h ↦ hnd ⟨_, v, h2.symm, h⟩⟩,
    fun h ↦ hns ⟨_, v, _, h1.symm, h2, hne_u, h⟩,
    fun h ↦ hnst ⟨_, v, _, h1.symm, h2, hne_u, h⟩⟩

private lemma ok4_of_four_nbrs {d k : ℕ} {f : (Fin d → Bool) → ℕ}
    (hf : IsTotalDiffVertexLabeling (hypercubeGraph d) k f)
    {v a₁ a₂ a₃ a₄ : Fin d → Bool} (i₁ i₂ i₃ i₄ : Fin d)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (e1 : Function.update v i₁ (!v i₁) = a₁) (e2 : Function.update v i₂ (!v i₂) = a₂)
    (e3 : Function.update v i₃ (!v i₃) = a₃) (e4 : Function.update v i₄ (!v i₄) = a₄) :
    ok4 (f v) (f a₁) (f a₂) (f a₃) (f a₄) = true := by
  have o12 := isTotalDiffVertexLabeling_of_ok2 hf v h12
  have o13 := isTotalDiffVertexLabeling_of_ok2 hf v h13
  have o14 := isTotalDiffVertexLabeling_of_ok2 hf v h14
  have o23 := isTotalDiffVertexLabeling_of_ok2 hf v h23
  have o24 := isTotalDiffVertexLabeling_of_ok2 hf v h24
  have o34 := isTotalDiffVertexLabeling_of_ok2 hf v h34
  rw [e1, e2] at o12; rw [e1, e3] at o13; rw [e1, e4] at o14
  rw [e2, e3] at o23; rw [e2, e4] at o24; rw [e3, e4] at o34
  simp [ok4, o12, o13, o14, o23, o24, o34]

private lemma isTotalDiffVertexLabeling_hypercubeGraph_of_check {d k : ℕ}
    {f : (Fin d → Bool) → ℕ} (hIcc : ∀ v, 1 ≤ f v ∧ f v ≤ k)
    (hAdj : ∀ v (i : Fin d), pairOk (f v) (f (Function.update v i (!v i))) = true)
    (hTri : ∀ v (i j : Fin d), i < j →
      f (Function.update v i (!v i)) ≠ f (Function.update v j (!v j)) ∧
      f (Function.update v i (!v i)) + f (Function.update v j (!v j)) ≠ 2 * f v) :
    IsTotalDiffVertexLabeling (hypercubeGraph d) k f := by
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun v ↦ Set.mem_Icc.mpr (hIcc v), fun u v h ↦ ?_, fun u v w h1 h2 huw hdist ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h
    exact pairOk_iff.mp (hAdj u i)
  · obtain ⟨i, hu⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h1.symm
    obtain ⟨j, hw⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h2; subst hu; subst hw
    have hij : i ≠ j := fun h ↦ huw (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨_, _⟩ := hTri v i j hlt
      change (f (Function.update v i (!v i)) - f v) +
          (f v - f (Function.update v i (!v i))) =
        (f v - f (Function.update v j (!v j))) +
          (f (Function.update v j (!v j)) - f v) at hdist
      omega
    · obtain ⟨_, _⟩ := hTri v j i hgt
      change (f (Function.update v i (!v i)) - f v) +
          (f v - f (Function.update v i (!v i))) =
        (f v - f (Function.update v j (!v j))) +
          (f (Function.update v j (!v j)) - f v) at hdist
      omega

private def boolTupleIdx {d : ℕ} (v : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if v i then 2 ^ i.1 else 0

private def eVec {d : ℕ} (i : Fin d) : Fin d → Bool := fun j ↦ decide (j = i)

private def wVec {d : ℕ} (a b : Fin d) : Fin d → Bool := fun i ↦ decide (i = a ∨ i = b)

private lemma wVec_comm {d : ℕ} (a b : Fin d) : wVec a b = wVec b a :=
  funext fun i ↦ by simp [wVec, or_comm]

private lemma eVec_adj {d : ℕ} (i : Fin d) : (hypercubeGraph d).Adj (fun _ ↦ false) (eVec i) :=
  hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, funext fun j ↦ by
    by_cases h : j = i <;> simp [eVec, h]⟩

private lemma eVec_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) : eVec i ≠ eVec j := fun h ↦ by
  simpa [eVec, hij] using congrFun h i

private lemma upd_eVec_eq {d : ℕ} (i j : Fin d) :
    Function.update (eVec i) j (!(eVec i) j) = if i = j then (fun _ ↦ false) else wVec i j := by
  funext l; by_cases hl : l = j <;> by_cases hij : i = j <;> simp [eVec, wVec, hl, hij, Ne.symm]

private lemma upd_eVec_self {d : ℕ} (i : Fin d) :
    Function.update (eVec i) i (!(eVec i) i) = (fun _ ↦ false) := by
  rw [upd_eVec_eq]; exact ite_eq_left rfl

private lemma upd_eVec_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Function.update (eVec i) j (!(eVec i) j) = wVec i j := by
  rw [upd_eVec_eq]; exact ite_eq_right hij

private lemma upd_eVec_gt {d : ℕ} {i j : Fin d} (hji : j < i) :
    Function.update (eVec i) j (!(eVec i) j) = wVec j i := by
  rw [upd_eVec_ne hji.ne', wVec_comm]

private lemma wVec_adj_eVec {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    (hypercubeGraph d).Adj (wVec a b) (eVec a) :=
  (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨b, (upd_eVec_ne hab).symm⟩).symm

private lemma wVec_common_adj {d : ℕ} {a b c d' : Fin d} (hab : a < b) (hcd : c < d')
    (hor : a = c ∨ a = d' ∨ b = c ∨ b = d') :
    ∃ z, (hypercubeGraph d).Adj (wVec a b) z ∧ (hypercubeGraph d).Adj z (wVec c d') := by
  rcases hor with rfl | rfl | rfl | rfl
  · exact ⟨eVec a, wVec_adj_eVec hab.ne, (wVec_adj_eVec hcd.ne).symm⟩
  · exact ⟨eVec a, wVec_adj_eVec hab.ne, (wVec_comm c a ▸ wVec_adj_eVec hcd.ne').symm⟩
  · exact ⟨eVec b, wVec_comm a b ▸ wVec_adj_eVec hab.ne', (wVec_adj_eVec hcd.ne).symm⟩
  · exact ⟨eVec b, wVec_comm a b ▸ wVec_adj_eVec hab.ne',
      (wVec_comm c b ▸ wVec_adj_eVec hcd.ne').symm⟩

private def hypercubeXorIso {d : ℕ} (a : Fin d → Bool) :
    hypercubeGraph d ≃g hypercubeGraph d where
  toFun v := fun i ↦ xor (v i) (a i)
  invFun v := fun i ↦ xor (v i) (a i)
  left_inv v := funext fun i ↦ by cases h1 : v i <;> cases h2 : a i <;> simp [h1, h2]
  right_inv v := funext fun i ↦ by cases h1 : v i <;> cases h2 : a i <;> simp [h1, h2]
  map_rel_iff' {x y} := by
    simp only [hypercubeGraph_adj]
    refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
    · intro he; apply hne; cases hx : x i <;> cases hy : y i <;> cases ha : a i <;> simp_all
    · have := heq j hj; cases hx : x j <;> cases hy : y j <;> cases ha : a j <;> simp_all
    · intro he; apply hne; cases hx : x i <;> cases hy : y i <;> cases ha : a i <;> simp_all
    · have := heq j hj; cases hx : x j <;> cases hy : y j <;> cases ha : a j <;> simp_all

end Helpers

/-! ### 2. Exact Hypercubes `Q_0, Q_1, Q_2, Q_3` -/

section CubesZeroToThree

/-- Exact value $\chi_{td}(Q_0) = 1$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_zero :
    totalDiffChromaticNumber (hypercubeGraph 0) = 1 := by
  rw [hypercubeGraph_eq_bot_iff.mpr rfl, totalDiffChromaticNumber_bot]

/-- Exact value $\chi_{td}(Q_1) = 3$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_one :
    totalDiffChromaticNumber (hypercubeGraph 1) = 3 := by
  have e : hypercubeGraph 1 ≃g completeGraph (Fin 2) :=
    (hammingGraphUniqueIsoTop (Fin 1) Bool).trans
      { toEquiv := finTwoEquiv.symm
        map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> decide }
  rw [totalDiffChromaticNumber_eq_of_iso e, totalDiffChromaticNumber_completeGraph_fin_two]

private def q2Witness (v : Fin 2 → Bool) : ℕ := #[1, 3, 5, 2].getD (boolTupleIdx v) 0

/-- Exact value $\chi_{td}(Q_2) = 5$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_two :
    totalDiffChromaticNumber (hypercubeGraph 2) = 5 := by
  rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr ⟨q2Witness, ?_⟩, fun m hm htdl ↦ ?_⟩
  · exact isTotalDiffVertexLabeling_hypercubeGraph_of_check
      (by decide) (by decide) (fun v i j hij ↦ by revert v i j hij; decide)
  · obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp htdl
    have hd : (hypercubeGraph 2).ediam ≤ 2 := ediam_le_of_edist_le fun x y ↦ by
      rw [edist_hypercubeGraph]
      exact Nat.cast_le.mpr ((hammingDist_le_card_fintype (x := x) (y := y)).trans (by simp))
    have hle : (Fintype.card (Fin 2 → Bool) : ℕ∞) ≤ (m : ℕ∞) :=
      (card_le_totalDiffChromaticNumber_of_ediam_le_two hd).trans
        (totalDiffChromaticNumber_le_coe_iff.mpr (hasTotalDiffLabeling_iff_vertex.mpr ⟨f, hf⟩))
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    have h4 : 4 ≤ m := by exact_mod_cast hle
    have hm_eq : m = 4 := by omega
    subst hm_eq
    have hinj := hf.injective_of_ediam_le_two hd
    have hsurj : Function.Surjective (fun v ↦ (⟨f v,
        Finset.mem_Icc.mpr (Set.mem_Icc.mp ((isTotalDiffVertexLabeling_iff.mp hf).1 v))⟩ :
        Finset.Icc 1 4)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), by decide⟩ |>.2
    obtain ⟨u, hu⟩ := hsurj ⟨1, by decide⟩; replace hu : f u = 1 := congrArg Subtype.val hu
    obtain ⟨v, hv⟩ := hsurj ⟨2, by decide⟩; replace hv : f v = 2 := congrArg Subtype.val hv
    obtain ⟨w, hw⟩ := hsurj ⟨4, by decide⟩; replace hw : f w = 4 := congrArg Subtype.val hw
    have hadj_vw : (hypercubeGraph 2).Adj v w := by
      have hne_uv : u ≠ v := fun h ↦ by subst h; omega
      have hne_uw : u ≠ w := fun h ↦ by subst h; omega
      have hne_vw : v ≠ w := fun h ↦ by subst h; omega
      have hna_uv : ¬ (hypercubeGraph 2).Adj u v := fun h ↦
        (isTotalDiffVertexLabeling_iff.mp hf).2.2.1
          (hasLabelDouble_iff.mpr ⟨v, u, h.symm, by omega⟩)
      have hQ2 : ∀ a b c : Fin 2 → Bool, a ≠ b → a ≠ c → b ≠ c →
          ¬ (hypercubeGraph 2).Adj a b → (hypercubeGraph 2).Adj b c := by decide
      exact hQ2 u v w hne_uv hne_uw hne_vw hna_uv
    exact (isTotalDiffVertexLabeling_iff.mp hf).2.2.1
      (hasLabelDouble_iff.mpr ⟨w, v, hadj_vw.symm, by omega⟩)

private def q3Witness (v : Fin 3 → Bool) : ℕ :=
  #[1, 3, 5, 7, 7, 2, 4, 6].getD (boolTupleIdx v) 0

/-- Exact value $\chi_{td}(Q_3) = 7$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_three :
    totalDiffChromaticNumber (hypercubeGraph 3) = 7 := by
  apply le_antisymm
  · rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_le_coe_iff,
      hasTotalDiffLabeling_iff_vertex]
    exact ⟨q3Witness, isTotalDiffVertexLabeling_hypercubeGraph_of_check
      (by decide) (by decide) (fun v i j hij ↦ by revert v i j hij; decide)⟩
  · exact seven_le_totalDiffChromaticNumber_of_isRegularOfDegree_three
      (isRegularOfDegree_hypercubeGraph 3)

end CubesZeroToThree

/-! ### 3. Exact Hypercube `Q_4` -/

section CubeFour

private def q4Witness (v : Fin 4 → Bool) : ℕ :=
  #[1, 3, 5, 8, 6, 2, 4, 9, 9, 7, 3, 2, 5, 8, 7, 6].getD (boolTupleIdx v) 0

private def boolWeight {d : ℕ} (v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ v i = true).card

private lemma boolWeight_add_eq_hammingDist {d : ℕ} (x y : Fin d → Bool) :
    boolWeight x + boolWeight y =
      hammingDist x y + 2 * (Finset.univ.filter fun i ↦ x i = true ∧ y i = true).card := by
  have hpt : ∀ i : Fin d, (if x i = true then 1 else 0) + (if y i = true then 1 else 0) =
      (if x i ≠ y i then 1 else 0) + 2 * (if x i = true ∧ y i = true then 1 else 0) :=
    fun i ↦ by cases x i <;> cases y i <;> rfl
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ)
    fun i _ ↦ hpt i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  simpa [boolWeight, hammingDist] using hsum

private lemma adj_mid_of_same_parity_four {x y : Fin 4 → Bool}
    (hp : boolWeight x % 2 = boolWeight y % 2) (hne : x ≠ y) (hnc : y ≠ fun i ↦ !x i) :
    ∃ z, (hypercubeGraph 4).Adj x z ∧ (hypercubeGraph 4).Adj z y := by
  have hsum := boolWeight_add_eq_hammingDist x y
  have hdist_pos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  have hdist_le : hammingDist x y ≤ 4 :=
    (hammingDist_le_card_fintype (x := x) (y := y)).trans (by simp)
  have hdist_lt : hammingDist x y < 4 := by
    by_contra hge
    have hfilter : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ y i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hammingDist] using (by omega : hammingDist x y = 4))
    apply hnc; funext i
    have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ x j ≠ y j) := by
      rw [hfilter]; exact Finset.mem_univ i
    have hi : x i ≠ y i := (Finset.mem_filter.mp hi_mem).2
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hdist2 : hammingDist x y = 2 := by omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp hdist_pos)
  refine ⟨Function.update x i (!x i), hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩, ?_⟩
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
  have hxy : (!x i) = y i := by cases hx : x i <;> cases hy : y i <;> simp_all
  rw [show (!x i) = y i from hxy]
  have hfilter : (Finset.univ.filter fun j ↦ Function.update x i (y i) j ≠ y j) =
      (Finset.univ.filter fun j ↦ x j ≠ y j).erase i := by
    ext j; by_cases hji : j = i <;> simp [hji]
  have hcard := Finset.card_erase_add_one
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩ :
      i ∈ Finset.univ.filter fun j : Fin 4 ↦ x j ≠ y j)
  rw [hammingDist] at hdist2; rw [hammingDist, hfilter]; omega

private def t3Four (a : Fin 4) : Fin 4 → Bool := fun i ↦ !decide (i = a)

private lemma t3Four_upd0 (i : Fin 4) :
    Function.update (t3Four i) i (!(t3Four i) i) = fun _ ↦ true := by
  fin_cases i <;> decide

private lemma t3Four_upd_ne {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Function.update (t3Four i) j (!(t3Four i) j) = wVec k l := by
  revert hij hik hil hjk hjl hkl; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    decide

private lemma t3Four_mid_adj {i m : Fin 4} (hm : m ≠ i) :
    ∃ z, (hypercubeGraph 4).Adj (t3Four i) z ∧ (hypercubeGraph 4).Adj z (eVec m) := by
  have hEx : ∃ k : Fin 4, k ≠ i ∧ k ≠ m := by revert hm; fin_cases i <;> fin_cases m <;> decide
  rcases hEx with ⟨k, hk1, hk2⟩
  refine ⟨wVec m k, ?_, wVec_adj_eVec hk2.symm⟩
  revert hm hk1 hk2
  fin_cases i <;> fin_cases m <;> fin_cases k <;> decide

private lemma wVec_ne_c0_four {i j : Fin 4} (hij : i ≠ j) :
    wVec i j ≠ (fun _ ↦ false) := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

private lemma wVec_ne_wVec_four {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) : wVec a b ≠ wVec c d := by
  revert hab hcd hne; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma t3Four_ne_eVec {i m : Fin 4} (hm : m ≠ i) : t3Four i ≠ eVec m := by
  revert hm; fin_cases i <;> fin_cases m <;> decide

private def s4List : List ℕ := [1, 2, 3, 5, 6, 7, 8]

private def q4StarConfigs : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  s4List.flatMap fun c ↦
    let r := s4List.filter (· != c)
    r.flatMap fun a0 ↦ (r.filter (a0 < ·)).flatMap fun a1 ↦
      (r.filter (a1 < ·)).flatMap fun a2 ↦ (r.filter (a2 < ·)).flatMap fun a3 ↦
        if ok4 c a0 a1 a2 a3 then [(c, a0, a1, a2, a3)] else []

private def q4StarNoExt (c a0 a1 a2 a3 : ℕ) : Bool :=
  let cand (x y : ℕ) := s4List.filter fun u ↦ u != c && ok2 x c u && ok2 y c u
  let hasT (x y z na nb nc : ℕ) :=
    s4List.any fun t ↦ t != na && t != nb && t != nc && ok4 t c x y z
  (cand a0 a1).all fun u01 ↦ (cand a0 a2).all fun u02 ↦ u02 == u01 ||
  (cand a0 a3).all fun u03 ↦ u03 == u01 || u03 == u02 || !ok4 a0 c u01 u02 u03 ||
  (cand a1 a2).all fun u12 ↦ u12 == u01 || u12 == u02 ||
  (cand a1 a3).all fun u13 ↦ u13 == u01 || u13 == u03 || u13 == u12 || !ok4 a1 c u01 u12 u13 ||
  (cand a2 a3).all fun u23 ↦ u23 == u02 || u23 == u03 || u23 == u12 || u23 == u13 ||
    !ok4 a2 c u02 u12 u23 || !ok4 a3 c u03 u13 u23 ||
    !(hasT u12 u13 u23 a1 a2 a3 && hasT u02 u03 u23 a0 a2 a3 &&
      hasT u01 u03 u13 a0 a1 a3 && hasT u01 u02 u12 a0 a1 a2)

private lemma q4StarConfigs_all_noExt :
    q4StarConfigs.all (fun cfg ↦
      q4StarNoExt cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2.1 cfg.2.2.2.2) = true := by decide

private lemma not_hasTotalDiffLabeling_hypercubeGraph_four_eight :
    ¬ HasTotalDiffLabeling (hypercubeGraph 4) 8 := by
  rw [hasTotalDiffLabeling_iff_vertex]; rintro ⟨f, hf⟩
  have hS4 : ∀ v, f v ∈ ({1, 2, 3, 5, 6, 7, 8} : Finset ℕ) :=
    mem_labelSet_of_isRegularOfDegree_four_eight (isRegularOfDegree_hypercubeGraph 4) hf
  let even4 : Finset (Fin 4 → Bool) := Finset.univ.filter fun v ↦ boolWeight v % 2 = 0
  have heven_lt : ({1, 2, 3, 5, 6, 7, 8} : Finset ℕ).card < even4.card := by decide
  obtain ⟨x₀, hx₀, x₁, hx₁, hxne, hfx⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := even4) (t := ({1, 2, 3, 5, 6, 7, 8} : Finset ℕ)) (f := f) heven_lt (fun v _ ↦ hS4 v)
  have hx_compl : x₁ = fun i ↦ !x₀ i := by
    by_contra hnc
    obtain ⟨z, hz1, hz2⟩ := adj_mid_of_same_parity_four
      ((Finset.mem_filter.mp hx₀).2.trans (Finset.mem_filter.mp hx₁).2.symm) hxne hnc
    exact (isTotalDiffVertexLabeling_iff.mp hf).2.2.2.1
      (hasLabelSandwich_iff.mpr ⟨x₀, z, x₁, hz1, hz2, hxne, hfx⟩)
  let g := f ∘ hypercubeXorIso x₀
  have hg : IsTotalDiffVertexLabeling (hypercubeGraph 4) 8 g :=
    hf.comp_injective_hom (hypercubeXorIso x₀).toHom (hypercubeXorIso x₀).injective
  have hg_compl0 : g (fun _ ↦ false) = g (fun _ ↦ true) := by
    have h0 : hypercubeXorIso x₀ (fun _ ↦ false) = x₀ := funext fun i ↦ by
      change xor false (x₀ i) = x₀ i; cases x₀ i <;> rfl
    have h1 : hypercubeXorIso x₀ (fun _ ↦ true) = x₁ := funext fun i ↦ by
      change xor true (x₀ i) = x₁ i; rw [hx_compl]; cases h : x₀ i <;> simp [h]
    change f (hypercubeXorIso x₀ (fun _ ↦ false)) = f (hypercubeXorIso x₀ (fun _ ↦ true))
    rw [h0, h1, hfx]
  have he_inj : Function.Injective (fun i : Fin 4 ↦ g (eVec i)) := fun i j hij ↦ by
    by_contra hne
    exact (isTotalDiffVertexLabeling_iff.mp hg).2.2.2.1 (hasLabelSandwich_iff.mpr
      ⟨eVec i, _, eVec j, (eVec_adj i).symm, eVec_adj j, eVec_ne hne, hij⟩)
  let S_e := Finset.univ.image (fun i : Fin 4 ↦ g (eVec i))
  have hS_e_card : S_e.card = 4 := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  let ord := S_e.orderIsoOfFin hS_e_card
  let invσ : Fin 4 → Fin 4 := fun j ↦ (Finset.mem_image.mp (ord j).2).choose
  have hinv_spec : ∀ j, g (eVec (invσ j)) = (ord j).1 := fun j ↦
    (Finset.mem_image.mp (ord j).2).choose_spec.2
  have hinv_inj : Function.Injective invσ := fun a b hab ↦
    ord.injective (Subtype.ext (by rw [← hinv_spec a, ← hinv_spec b, hab]))
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective invσ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinv_inj, rfl⟩)
  let h : (Fin 4 → Bool) → ℕ := fun v ↦ g (fun i ↦ v (σ.symm i))
  have hh : IsTotalDiffVertexLabeling (hypercubeGraph 4) 8 h :=
    hg.comp_injective_hom (hammingGraphCongr σ (Equiv.refl Bool)).toHom
      (hammingGraphCongr σ (Equiv.refl Bool)).injective
  have hh_mem : ∀ v, h v ∈ s4List := fun v ↦ by
    simpa [s4List] using mem_labelSet_of_isRegularOfDegree_four_eight
      (isRegularOfDegree_hypercubeGraph 4) hh v
  have hh_compl : h (fun _ ↦ false) = h (fun _ ↦ true) := hg_compl0
  have hhe : ∀ j : Fin 4, h (eVec j) = (ord j).1 := fun j ↦ by
    have heq : (fun i ↦ eVec j (σ.symm i)) = eVec (invσ j) := funext fun i ↦ by
      have hσ : σ j = invσ j := rfl; simp [eVec, Equiv.symm_apply_eq, hσ]
    change g (fun i ↦ eVec j (σ.symm i)) = (ord j).1; rw [heq]; exact hinv_spec j
  have h_sort : h (eVec 0) < h (eVec 1) ∧ h (eVec 1) < h (eVec 2) ∧ h (eVec 2) < h (eVec 3) := by
    rw [hhe 0, hhe 1, hhe 2, hhe 3]
    exact ⟨ord.strictMono (by decide), ord.strictMono (by decide), ord.strictMono (by decide)⟩
  let c0 : Fin 4 → Bool := fun _ ↦ false
  have hno_sw : ∀ a b : Fin 4 → Bool, (∃ z, (hypercubeGraph 4).Adj a z ∧
      (hypercubeGraph 4).Adj z b) → a ≠ b → h a ≠ h b := fun a b ⟨z, h1, h2⟩ hab heq ↦
    (isTotalDiffVertexLabeling_iff.mp hh).2.2.2.1
      (hasLabelSandwich_iff.mpr ⟨a, z, b, h1, h2, hab, heq⟩)
  have he_ne_c0 : ∀ i : Fin 4, h (eVec i) ≠ h c0 := fun i ↦
    (isTotalDiffVertexLabeling_iff.mp hh).2.1 (eVec_adj i).symm
  have upd0 : ∀ i : Fin 4, Function.update c0 i (!c0 i) = eVec i := fun i ↦ by
    fin_cases i <;> decide
  have hok_c0 := ok4_of_four_nbrs hh 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (upd0 0) (upd0 1) (upd0 2) (upd0 3)
  have hcfg : (h c0, h (eVec 0), h (eVec 1), h (eVec 2), h (eVec 3)) ∈ q4StarConfigs := by
    simp only [q4StarConfigs, List.mem_flatMap, List.mem_filter, bne_iff_ne, decide_eq_true_eq]
    exact ⟨h c0, hh_mem _, h (eVec 0), ⟨hh_mem _, he_ne_c0 0⟩,
      h (eVec 1), ⟨⟨hh_mem _, he_ne_c0 1⟩, h_sort.1⟩,
      h (eVec 2), ⟨⟨hh_mem _, he_ne_c0 2⟩, h_sort.2.1⟩,
      h (eVec 3), ⟨⟨hh_mem _, he_ne_c0 3⟩, h_sort.2.2⟩, by simp [hok_c0]⟩
  have hnoext := (List.all_eq_true.mp q4StarConfigs_all_noExt) _ hcfg
  dsimp only [q4StarNoExt] at hnoext
  have hcand : ∀ {i j : Fin 4}, i ≠ j →
      h (wVec i j) ∈ s4List.filter fun u ↦ u != h c0 && ok2 (h (eVec i)) (h c0) u &&
        ok2 (h (eVec j)) (h c0) u := fun {i j} hij ↦ by
    refine List.mem_filter.mpr ⟨hh_mem _, ?_⟩
    have ha1 : (hypercubeGraph 4).Adj (wVec i j) (eVec i) := wVec_adj_eVec hij
    have hsw : h (wVec i j) ≠ h c0 :=
      hno_sw _ _ ⟨eVec i, ha1, (eVec_adj i).symm⟩ (wVec_ne_c0_four hij)
    have hi2 := isTotalDiffVertexLabeling_of_ok2 hh (eVec i) hij
    have hj2 := isTotalDiffVertexLabeling_of_ok2 hh (eVec j) hij.symm
    rw [upd_eVec_self, upd_eVec_ne hij] at hi2
    rw [upd_eVec_self, upd_eVec_ne hij.symm, wVec_comm j i] at hj2
    change ok2 (h (eVec i)) (h c0) (h (wVec i j)) = true at hi2
    change ok2 (h (eVec j)) (h c0) (h (wVec i j)) = true at hj2
    simp [hsw, hi2, hj2]
  have hok_e0 : ok4 (h (eVec 0)) (h c0) (h (wVec 0 1)) (h (wVec 0 2)) (h (wVec 0 3)) = true :=
    ok4_of_four_nbrs hh (v := eVec 0) 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (upd_eVec_self 0) (upd_eVec_ne (by decide))
      (upd_eVec_ne (by decide)) (upd_eVec_ne (by decide))
  have hok_e1 : ok4 (h (eVec 1)) (h c0) (h (wVec 0 1)) (h (wVec 1 2)) (h (wVec 1 3)) = true :=
    ok4_of_four_nbrs hh (v := eVec 1) 1 0 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (upd_eVec_self 1) (upd_eVec_gt (by decide))
      (upd_eVec_ne (by decide)) (upd_eVec_ne (by decide))
  have hok_e2 : ok4 (h (eVec 2)) (h c0) (h (wVec 0 2)) (h (wVec 1 2)) (h (wVec 2 3)) = true :=
    ok4_of_four_nbrs hh (v := eVec 2) 2 0 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (upd_eVec_self 2) (upd_eVec_gt (by decide))
      (upd_eVec_gt (by decide)) (upd_eVec_ne (by decide))
  have hok_e3 : ok4 (h (eVec 3)) (h c0) (h (wVec 0 3)) (h (wVec 1 3)) (h (wVec 2 3)) = true :=
    ok4_of_four_nbrs hh (v := eVec 3) 3 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (upd_eVec_self 3) (upd_eVec_gt (by decide))
      (upd_eVec_gt (by decide)) (upd_eVec_gt (by decide))
  have hsw_w : ∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      (a = c ∨ a = d ∨ b = c ∨ b = d) → h (wVec a b) ≠ h (wVec c d) := fun a b c d hab hcd hne hor ↦
    hno_sw _ _ (wVec_common_adj hab hcd hor) (wVec_ne_wVec_four hab hcd hne)
  have h1 := List.all_eq_true.mp hnoext _ (hcand (by decide : (0 : Fin 4) ≠ 1))
  have h2 := List.all_eq_true.mp h1 _ (hcand (by decide : (0 : Fin 4) ≠ 2))
  simp only [Bool.or_eq_true, beq_iff_eq,
    hsw_w 0 2 0 1 (by decide) (by decide) (by decide) (by decide), false_or] at h2
  have h3 := List.all_eq_true.mp h2 _ (hcand (by decide : (0 : Fin 4) ≠ 3))
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    hsw_w 0 3 0 1 (by decide) (by decide) (by decide) (by decide),
    hsw_w 0 3 0 2 (by decide) (by decide) (by decide) (by decide),
    hok_e0, Bool.true_eq_false, false_or] at h3
  have h4 := List.all_eq_true.mp h3 _ (hcand (by decide : (1 : Fin 4) ≠ 2))
  simp only [Bool.or_eq_true, beq_iff_eq,
    hsw_w 1 2 0 1 (by decide) (by decide) (by decide) (by decide),
    hsw_w 1 2 0 2 (by decide) (by decide) (by decide) (by decide),
    false_or] at h4
  have h5 := List.all_eq_true.mp h4 _ (hcand (by decide : (1 : Fin 4) ≠ 3))
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    hsw_w 1 3 0 1 (by decide) (by decide) (by decide) (by decide),
    hsw_w 1 3 0 3 (by decide) (by decide) (by decide) (by decide),
    hsw_w 1 3 1 2 (by decide) (by decide) (by decide) (by decide),
    hok_e1, Bool.true_eq_false, false_or] at h5
  have h6 := List.all_eq_true.mp h5 _ (hcand (by decide : (2 : Fin 4) ≠ 3))
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    hsw_w 2 3 0 2 (by decide) (by decide) (by decide) (by decide),
    hsw_w 2 3 0 3 (by decide) (by decide) (by decide) (by decide),
    hsw_w 2 3 1 2 (by decide) (by decide) (by decide) (by decide),
    hsw_w 2 3 1 3 (by decide) (by decide) (by decide) (by decide),
    hok_e2, hok_e3, Bool.true_eq_false, false_or] at h6
  have ht_ok : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (s4List.any fun t ↦ t != h (eVec j) && t != h (eVec k) && t != h (eVec l) &&
        ok4 t (h c0) (h (wVec j k)) (h (wVec j l)) (h (wVec k l))) = true := by
    intro i j k l hij hik hil hjk hjl hkl
    refine List.any_eq_true.mpr ⟨h (t3Four i), hh_mem _, ?_⟩
    have hok := ok4_of_four_nbrs hh i l k j hil hik hij hkl.symm hjl.symm hjk.symm
      (t3Four_upd0 i) (t3Four_upd_ne hil hij hik hjl.symm hkl.symm hjk)
      (t3Four_upd_ne hik hij hil hjk.symm hkl hjl) (t3Four_upd_ne hij hik hil hjk hjl hkl)
    have hsw : ∀ m : Fin 4, m ≠ i → h (t3Four i) ≠ h (eVec m) := fun m hm ↦
      hno_sw _ _ (t3Four_mid_adj hm) (t3Four_ne_eVec hm)
    rw [← hh_compl] at hok
    change ok4 (h (t3Four i)) (h c0) (h (wVec j k)) (h (wVec j l)) (h (wVec k l)) = true at hok
    simp [hsw j hij.symm, hsw k hik.symm, hsw l hil.symm, hok]
  have ht0 := ht_ok 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht1 := ht_ok 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht2 := ht_ok 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht3 := ht_ok 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [ht0, ht1, ht2, ht3] at h6

/-- Exact value $\chi_{td}(Q_4) = 9$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_four :
    totalDiffChromaticNumber (hypercubeGraph 4) = 9 := by
  rw [show (9 : ℕ∞) = ((9 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr ⟨q4Witness, ?_⟩, fun m hm htdl ↦ ?_⟩
  · exact isTotalDiffVertexLabeling_hypercubeGraph_of_check
      (by decide) (by decide) (fun v i j hij ↦ by fin_cases i <;> revert v j hij <;> decide)
  · exact not_hasTotalDiffLabeling_hypercubeGraph_four_eight (htdl.mono (by omega))

end CubeFour

end Papers.arxiv_2107_11706

end
