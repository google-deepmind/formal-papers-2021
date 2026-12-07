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
# Exact Total Difference Chromatic Number of the `5`-Dimensional Hypercube `Q_5`

This module establishes the exact value $\chi_{td}(Q_5) = 10$ stated in Section 4 ("Cloning and
hypercubes") of `arXiv:2107.11706v3`, under standard Lean axioms (`Q_0, ..., Q_4` live in
`Papers.arxiv_2107_11706.SmallHypercubes`). The upper bound is certified by an explicit
periodic `10`-total difference vertex labeling `q5Witness`, and the lower bound combines the
degree-`5` star-elimination restriction to `{1, 2, 3, 6, 7, 8, 9}` with an exhaustive
neighborhood extension elimination of `9`-labelings.

## Source correspondence

Corresponds to Section 4 ("Cloning and hypercubes", line 1137) of `arXiv:2107.11706v3`
(`main.tex`):
- `totalDiffChromaticNumber_hypercubeGraph_five`.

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

private def ok5 (c a₁ a₂ a₃ a₄ a₅ : ℕ) : Bool :=
  ok4 c a₁ a₂ a₃ a₄ && pairOk c a₅ && a₁ != a₅ && a₁ + a₅ != 2 * c &&
    a₂ != a₅ && a₂ + a₅ != 2 * c && a₃ != a₅ && a₃ + a₅ != 2 * c &&
    a₄ != a₅ && a₄ + a₅ != 2 * c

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

private lemma ok5_of_five_nbrs {d k : ℕ} {f : (Fin d → Bool) → ℕ}
    (hf : IsTotalDiffVertexLabeling (hypercubeGraph d) k f)
    {v a₁ a₂ a₃ a₄ a₅ : Fin d → Bool} (i₁ i₂ i₃ i₄ i₅ : Fin d)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h15 : i₁ ≠ i₅)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h25 : i₂ ≠ i₅)
    (h34 : i₃ ≠ i₄) (h35 : i₃ ≠ i₅) (h45 : i₄ ≠ i₅)
    (e1 : Function.update v i₁ (!v i₁) = a₁) (e2 : Function.update v i₂ (!v i₂) = a₂)
    (e3 : Function.update v i₃ (!v i₃) = a₃) (e4 : Function.update v i₄ (!v i₄) = a₄)
    (e5 : Function.update v i₅ (!v i₅) = a₅) :
    ok5 (f v) (f a₁) (f a₂) (f a₃) (f a₄) (f a₅) = true := by
  have h4 := ok4_of_four_nbrs hf i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34 e1 e2 e3 e4
  have o15 := isTotalDiffVertexLabeling_of_ok2 hf v h15
  have o25 := isTotalDiffVertexLabeling_of_ok2 hf v h25
  have o35 := isTotalDiffVertexLabeling_of_ok2 hf v h35
  have o45 := isTotalDiffVertexLabeling_of_ok2 hf v h45
  rw [e1, e5] at o15; rw [e2, e5] at o25; rw [e3, e5] at o35; rw [e4, e5] at o45
  simp only [ok2_iff] at o15 o25 o35 o45
  simp [ok5, h4, pairOk_iff, o15, o25, o35, o45]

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

/-! ### 2. Exact Hypercube `Q_5` -/

section CubeFive

private def q5Arr : Array ℕ :=
  #[1, 6, 7, 10, 8, 9, 2, 3, 9, 8, 3, 2, 6, 1, 10, 7,
    10, 7, 6, 1, 3, 2, 9, 8, 2, 3, 8, 9, 7, 10, 1, 6]

private def q5At (m : ℕ) : ℕ := q5Arr.getD m 0

private def q5Witness (v : Fin 5 → Bool) : ℕ := q5At (boolTupleIdx v)

private lemma q5At_bounds :
    (List.range 32).all (fun m ↦ decide (1 ≤ q5At m ∧ q5At m ≤ 10)) = true := by decide

private lemma q5At_adj : (List.range 32).all (fun m ↦
    (List.finRange 5).all fun i ↦ pairOk (q5At m) (q5At (m ^^^ 2 ^ i.1))) = true := by decide

private lemma q5At_tri (half : Bool) (i : Fin 5) :
    (List.range 16).all (fun lo ↦
      let m := if half then lo + 16 else lo
      (List.finRange 5).all fun j ↦ !(i < j) ||
        (q5At (m ^^^ 2 ^ i.1) != q5At (m ^^^ 2 ^ j.1) &&
         q5At (m ^^^ 2 ^ i.1) + q5At (m ^^^ 2 ^ j.1) != 2 * q5At m)) = true := by
  cases half <;> fin_cases i <;> decide

private lemma boolTupleIdx_five_lt (v : Fin 5 → Bool) : boolTupleIdx v < 32 := by revert v; decide

private lemma boolTupleIdx_five_update (v : Fin 5 → Bool) (i : Fin 5) :
    boolTupleIdx (Function.update v i (!v i)) = boolTupleIdx v ^^^ 2 ^ i.1 := by
  fin_cases i <;> revert v <;> decide

private def s5List : List ℕ := [1, 2, 3, 6, 7, 8, 9]

private def q5Configs : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [1, 2].flatMap fun v0 ↦
    let rem := [1, 2, 7, 8, 9].filter (· != v0)
    rem.flatMap fun a ↦ (rem.filter (· != a)).flatMap fun b ↦
      (rem.filter fun x ↦ x != a && x != b).flatMap fun c ↦
        (rem.filter fun x ↦ x != a && x != b && x != c).map fun d ↦ (v0, a, b, c, d)

private def q5NoExt (v0 w01 w02 w03 w04 : ℕ) : Bool :=
  !ok5 3 v0 w01 w02 w03 w04 || !ok5 v0 3 6 7 8 9 ||
  !ok2 w01 3 6 || !ok2 w02 3 7 || !ok2 w03 3 8 || !ok2 w04 3 9 ||
  let f (p q np nq : ℕ) := s5List.filter fun x ↦
    x != p && x != q && ok2 x p q && v0 != x && v0 + x != 2 * p &&
    np != x && np + x != 2 * p && nq != x && nq + x != 2 * q
  (f 6 7 w01 w02).all fun w12 ↦ (f 6 8 w01 w03).all fun w13 ↦ (f 6 9 w01 w04).all fun w14 ↦
    !ok5 6 v0 w01 w12 w13 w14 ||
    (f 7 8 w02 w03).all fun w23 ↦ (f 7 9 w02 w04).all fun w24 ↦
      !ok5 7 v0 w02 w12 w23 w24 ||
      (f 8 9 w03 w04).all fun w34 ↦ !(ok5 8 v0 w03 w13 w23 w34 && ok5 9 v0 w04 w14 w24 w34)

private lemma q5Configs_all_noExt :
    q5Configs.all (fun cfg ↦
      q5NoExt cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2.1 cfg.2.2.2.2) = true := by decide

private lemma wVec_upd_lt {a b : Fin 5} (hab : a < b) :
    Function.update (wVec a b) b (!(wVec a b) b) = eVec a := by
  revert hab; fin_cases a <;> fin_cases b <;> decide

private lemma wVec_upd_gt {a b : Fin 5} (hab : a < b) :
    Function.update (wVec a b) a (!(wVec a b) a) = eVec b := by
  revert hab; fin_cases a <;> fin_cases b <;> decide

private lemma wVec_ne_c0_five {j : Fin 4} : wVec 0 j.succ ≠ (fun _ ↦ false) := by
  fin_cases j <;> decide

private lemma wVec_pw_zero_five {a b : Fin 4} (hab : a ≠ b) :
    wVec 0 a.succ ≠ wVec 0 b.succ := by
  revert hab; fin_cases a <;> fin_cases b <;> decide

private lemma wVec_ne_five {a b c d : Fin 5} (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d)) :
    wVec a b ≠ wVec c d := by
  revert hab hcd hne; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma wVec_cand_mem_five {h : (Fin 5 → Bool) → ℕ}
    (hh : IsTotalDiffVertexLabeling (hypercubeGraph 5) 9 h)
    (hh_mem : ∀ v, h v ∈ s5List) {i j : Fin 5} (hi0 : 0 < i) (hij : i < j) :
    h (wVec i j) ∈ s5List.filter fun x ↦
      x != h (eVec i) && x != h (eVec j) && ok2 x (h (eVec i)) (h (eVec j)) &&
      h (fun _ ↦ false) != x && h (fun _ ↦ false) + x != 2 * h (eVec i) &&
      h (wVec 0 i) != x && h (wVec 0 i) + x != 2 * h (eVec i) &&
      h (wVec 0 j) != x && h (wVec 0 j) + x != 2 * h (eVec j) := by
  obtain ⟨-, hne, -, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hh
  rw [hasLabelSandwich_iff] at hns; rw [hasLabelStaircase_iff] at hnst
  have he_i : (hypercubeGraph 5).Adj (wVec i j) (eVec i) := wVec_adj_eVec hij.ne
  have he_j : (hypercubeGraph 5).Adj (wVec i j) (eVec j) :=
    wVec_comm i j ▸ wVec_adj_eVec hij.ne'
  have h0i : (hypercubeGraph 5).Adj (fun _ ↦ false) (eVec i) := eVec_adj i
  have hw0i : (hypercubeGraph 5).Adj (wVec 0 i) (eVec i) :=
    wVec_comm 0 i ▸ wVec_adj_eVec hi0.ne'
  have hw0j : (hypercubeGraph 5).Adj (wVec 0 j) (eVec j) :=
    wVec_comm 0 j ▸ wVec_adj_eVec (hi0.trans hij).ne'
  have h0_ne : (fun _ : Fin 5 ↦ false) ≠ wVec i j := by
    revert hi0 hij; fin_cases i <;> fin_cases j <;> decide
  have hw0i_ne : wVec 0 i ≠ wVec i j := wVec_ne_five hi0 hij (by
    intro hEq; exact hi0.ne' (congrArg Prod.fst hEq).symm)
  have hw0j_ne : wVec 0 j ≠ wVec i j := wVec_ne_five (hi0.trans hij) hij (by
    intro hEq; exact hi0.ne' (congrArg Prod.fst hEq).symm)
  have hok : ok2 (h (wVec i j)) (h (eVec i)) (h (eVec j)) = true := by
    have h2 := isTotalDiffVertexLabeling_of_ok2 hh (wVec i j) hij.ne'
    rwa [wVec_upd_lt hij, wVec_upd_gt hij] at h2
  refine List.mem_filter.mpr ⟨hh_mem _, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hne he_i, hne he_j⟩, hok⟩,
    fun he ↦ hns ⟨_, _, _, h0i, he_i.symm, h0_ne, he⟩⟩,
    fun ha ↦ hnst ⟨_, _, _, h0i, he_i.symm, h0_ne, ha⟩⟩,
    fun he ↦ hns ⟨_, _, _, hw0i, he_i.symm, hw0i_ne, he⟩⟩,
    fun ha ↦ hnst ⟨_, _, _, hw0i, he_i.symm, hw0i_ne, ha⟩⟩,
    fun he ↦ hns ⟨_, _, _, hw0j, he_j.symm, hw0j_ne, he⟩⟩,
    fun ha ↦ hnst ⟨_, _, _, hw0j, he_j.symm, hw0j_ne, ha⟩⟩

private lemma not_hasTotalDiffLabeling_hypercubeGraph_five_nine :
    ¬ HasTotalDiffLabeling (hypercubeGraph 5) 9 := by
  rw [hasTotalDiffLabeling_iff_vertex]; rintro ⟨f, hf⟩
  have hS5 : ∀ v, f v ∈ ({1, 2, 3, 6, 7, 8, 9} : Finset ℕ) :=
    mem_labelSet_of_isRegularOfDegree_five_nine (isRegularOfDegree_hypercubeGraph 5) hf
  have hex12 : ∃ u, f u ∈ ({1, 2} : Finset ℕ) := by
    by_contra hnone; push Not at hnone
    let z0 : Fin 5 → Bool := fun _ ↦ false
    let pts : Option (Fin 5) → Fin 5 → Bool | none => z0 | some i => Function.update z0 i true
    have hinj : Function.Injective (f ∘ pts) := fun a b hab ↦ by
      rcases a with _ | i <;> rcases b with _ | j
      · rfl
      · exact False.elim ((isTotalDiffVertexLabeling_iff.mp hf).2.1
          (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩) hab)
      · exact False.elim ((isTotalDiffVertexLabeling_iff.mp hf).2.1
          (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩).symm hab)
      · by_contra hij
        have hne : Function.update z0 i true ≠ Function.update z0 j true := fun h ↦ by
          have := congrFun h i
          simp [Function.update_of_ne (fun h' ↦ hij (congrArg some h'))] at this
        exact (isTotalDiffVertexLabeling_iff.mp hf).2.2.2.1 (hasLabelSandwich_iff.mpr
          ⟨_, _, _, (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩).symm,
            hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩, hne, hab⟩)
    have hsub : Finset.univ.image (f ∘ pts) ⊆ ({3, 6, 7, 8, 9} : Finset ℕ) := fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      have h1 := hS5 (pts x); have h2 := hnone (pts x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      rcases h1 with h | h | h | h | h | h | h <;> simp_all
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at hcard
    have : ({3, 6, 7, 8, 9} : Finset ℕ).card = 5 := by decide
    omega
  obtain ⟨u, hu12⟩ := hex12
  let g := f ∘ hypercubeXorIso u
  have hg : IsTotalDiffVertexLabeling (hypercubeGraph 5) 9 g :=
    hf.comp_injective_hom (hypercubeXorIso u).toHom (hypercubeXorIso u).injective
  have hg0 : g (fun _ ↦ false) ∈ ({1, 2} : Finset ℕ) := by
    have h0 : hypercubeXorIso u (fun _ ↦ false) = u := funext fun i ↦ by
      change xor false (u i) = u i; cases u i <;> rfl
    change f (hypercubeXorIso u (fun _ ↦ false)) ∈ _; rwa [h0]
  have he_inj : Function.Injective (fun i : Fin 5 ↦ g (eVec i)) := fun i j hij ↦ by
    by_contra hne
    exact (isTotalDiffVertexLabeling_iff.mp hg).2.2.2.1 (hasLabelSandwich_iff.mpr
      ⟨eVec i, _, eVec j, (eVec_adj i).symm, eVec_adj j, eVec_ne hne, hij⟩)
  have he_sub :
      Finset.univ.image (fun i : Fin 5 ↦ g (eVec i)) ⊆ ({3, 6, 7, 8, 9} : Finset ℕ) := by
    intro y hy; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have h1 := mem_labelSet_of_isRegularOfDegree_five_nine
      (isRegularOfDegree_hypercubeGraph 5) hg (eVec i)
    have hne := (isTotalDiffVertexLabeling_iff.mp hg).2.1 (eVec_adj i)
    have hnd1 : g (eVec i) ≠ 2 * g (fun _ ↦ false) := fun h ↦
      (isTotalDiffVertexLabeling_iff.mp hg).2.2.1
        (hasLabelDouble_iff.mpr ⟨eVec i, _, (eVec_adj i).symm, h⟩)
    have hnd2 : g (fun _ ↦ false) ≠ 2 * g (eVec i) := fun h ↦
      (isTotalDiffVertexLabeling_iff.mp hg).2.2.1
        (hasLabelDouble_iff.mpr ⟨_, eVec i, eVec_adj i, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hg0 ⊢; omega
  have he_eq : Finset.univ.image (fun i : Fin 5 ↦ g (eVec i)) = ({3, 6, 7, 8, 9} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le he_sub (by
      rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]; decide)
  let tgt : Fin 5 → ℕ := ![3, 6, 7, 8, 9]
  have hmem_img : ∀ j : Fin 5, tgt j ∈ Finset.univ.image (fun i : Fin 5 ↦ g (eVec i)) :=
    fun j ↦ by rw [he_eq]; fin_cases j <;> decide
  let invσ : Fin 5 → Fin 5 := fun j ↦ (Finset.mem_image.mp (hmem_img j)).choose
  have hinv_spec : ∀ j, g (eVec (invσ j)) = tgt j := fun j ↦
    (Finset.mem_image.mp (hmem_img j)).choose_spec.2
  have hinv_inj : Function.Injective invσ := fun a b hab ↦ by
    have : tgt a = tgt b := by rw [← hinv_spec a, ← hinv_spec b, hab]
    fin_cases a <;> fin_cases b <;> revert this <;> decide
  let σ : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective invσ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinv_inj, rfl⟩)
  let h : (Fin 5 → Bool) → ℕ := fun v ↦ g (fun i ↦ v (σ.symm i))
  have hh : IsTotalDiffVertexLabeling (hypercubeGraph 5) 9 h :=
    hg.comp_injective_hom (hammingGraphCongr σ (Equiv.refl Bool)).toHom
      (hammingGraphCongr σ (Equiv.refl Bool)).injective
  have hh_mem : ∀ v, h v ∈ s5List := fun v ↦ by
    simpa [s5List] using mem_labelSet_of_isRegularOfDegree_five_nine
      (isRegularOfDegree_hypercubeGraph 5) hh v
  have hh0 : h (fun _ ↦ false) ∈ ({1, 2} : Finset ℕ) := by simpa [h] using hg0
  have hhe : ∀ j : Fin 5, h (eVec j) = tgt j := fun j ↦ by
    have heq : (fun i ↦ eVec j (σ.symm i)) = eVec (invσ j) := funext fun i ↦ by
      have hσ : σ j = invσ j := rfl; simp [eVec, Equiv.symm_apply_eq, hσ]
    change g (fun i ↦ eVec j (σ.symm i)) = tgt j; rw [heq]; exact hinv_spec j
  have hhe0 : h (eVec 0) = 3 := hhe 0
  have hhe1 : h (eVec 1) = 6 := hhe 1
  have hhe2 : h (eVec 2) = 7 := hhe 2
  have hhe3 : h (eVec 3) = 8 := hhe 3
  have hhe4 : h (eVec 4) = 9 := hhe 4
  have upd0 : ∀ i : Fin 5, Function.update (fun _ : Fin 5 ↦ false) i true = eVec i := fun i ↦ by
    fin_cases i <;> decide
  have ok2_w : ∀ a b : Fin 5, a < b → ok2 (h (wVec a b)) (h (eVec a)) (h (eVec b)) = true :=
    fun a b hab ↦ by
      have h2 := isTotalDiffVertexLabeling_of_ok2 hh (wVec a b) hab.ne'
      rwa [wVec_upd_lt hab, wVec_upd_gt hab] at h2
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h03 : (0 : Fin 5) ≠ 3 := by decide
  have h04 : (0 : Fin 5) ≠ 4 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  have h13 : (1 : Fin 5) ≠ 3 := by decide
  have h14 : (1 : Fin 5) ≠ 4 := by decide
  have h23 : (2 : Fin 5) ≠ 3 := by decide
  have h24 : (2 : Fin 5) ≠ 4 := by decide
  have h34 : (3 : Fin 5) ≠ 4 := by decide
  have hok_e0 := ok5_of_five_nbrs hh (v := eVec 0) 0 1 2 3 4 h01 h02 h03 h04
    h12 h13 h14 h23 h24 h34 (upd_eVec_self 0) (upd_eVec_ne h01) (upd_eVec_ne h02)
    (upd_eVec_ne h03) (upd_eVec_ne h04)
  have hok_e1 := ok5_of_five_nbrs hh (v := eVec 1) 1 0 2 3 4 h01.symm h12 h13 h14
    h02 h03 h04 h23 h24 h34 (upd_eVec_self 1) (upd_eVec_gt (by decide)) (upd_eVec_ne h12)
    (upd_eVec_ne h13) (upd_eVec_ne h14)
  have hok_e2 := ok5_of_five_nbrs hh (v := eVec 2) 2 0 1 3 4 h02.symm h12.symm h23 h24
    h01 h03 h04 h13 h14 h34 (upd_eVec_self 2) (upd_eVec_gt (by decide)) (upd_eVec_gt (by decide))
    (upd_eVec_ne h23) (upd_eVec_ne h24)
  have hok_e3 := ok5_of_five_nbrs hh (v := eVec 3) 3 0 1 2 4 h03.symm h13.symm h23.symm h34
    h01 h02 h04 h12 h14 h24 (upd_eVec_self 3) (upd_eVec_gt (by decide)) (upd_eVec_gt (by decide))
    (upd_eVec_gt (by decide)) (upd_eVec_ne h34)
  have hok_e4 := ok5_of_five_nbrs hh (v := eVec 4) 4 0 1 2 3 h04.symm h14.symm h24.symm h34.symm
    h01 h02 h03 h12 h13 h23 (upd_eVec_self 4) (upd_eVec_gt (by decide)) (upd_eVec_gt (by decide))
    (upd_eVec_gt (by decide)) (upd_eVec_gt (by decide))
  have hok_0 := ok5_of_five_nbrs hh (v := fun _ ↦ false) 0 1 2 3 4 h01 h02 h03 h04
    h12 h13 h14 h23 h24 h34 (upd0 0) (upd0 1) (upd0 2) (upd0 3) (upd0 4)
  rw [hhe0] at hok_e0; rw [hhe1] at hok_e1; rw [hhe2] at hok_e2
  rw [hhe3] at hok_e3; rw [hhe4] at hok_e4; rw [hhe0, hhe1, hhe2, hhe3, hhe4] at hok_0
  obtain ⟨-, hne_h, hnd_h, hns_h, -⟩ := isTotalDiffVertexLabeling_iff.mp hh
  rw [hasLabelDouble_iff] at hnd_h; rw [hasLabelSandwich_iff] at hns_h
  have hw0_mem : ∀ j : Fin 4,
      h (wVec 0 j.succ) ∈ [1, 2, 7, 8, 9].filter (· != h (fun _ ↦ false)) := fun j ↦ by
    have hmem := hh_mem (wVec 0 j.succ)
    have hew : (hypercubeGraph 5).Adj (wVec 0 j.succ) (eVec 0) :=
      wVec_adj_eVec j.succ_ne_zero.symm
    have hne_3 : h (wVec 0 j.succ) ≠ 3 := hhe0 ▸ hne_h hew
    have hnd_a : h (wVec 0 j.succ) ≠ 6 := fun hEq ↦
      hnd_h ⟨wVec 0 j.succ, eVec 0, hew, by rw [hEq, hhe0]⟩
    have hdist0 : h (wVec 0 j.succ) ≠ h (fun _ ↦ false) := fun hEq ↦
      hns_h ⟨wVec 0 j.succ, eVec 0, fun _ ↦ false, hew, (eVec_adj 0).symm,
        wVec_ne_c0_five, hEq⟩
    simp only [s5List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne]
    exact ⟨by omega, hdist0⟩
  have hw0_pw : ∀ a b : Fin 4, a ≠ b → h (wVec 0 a.succ) ≠ h (wVec 0 b.succ) := fun a b hab ↦
    fun hEq ↦ hns_h ⟨wVec 0 a.succ, eVec 0, wVec 0 b.succ, wVec_adj_eVec a.succ_ne_zero.symm,
      (wVec_adj_eVec b.succ_ne_zero.symm).symm, wVec_pw_zero_five hab, hEq⟩
  have hcfg_mem :
      (h (fun _ ↦ false), h (wVec 0 1), h (wVec 0 2), h (wVec 0 3), h (wVec 0 4)) ∈
        q5Configs := by
    simp only [q5Configs, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨h (fun _ ↦ false), by simpa using hh0, h (wVec 0 1), hw0_mem 0, h (wVec 0 2),
      List.mem_filter.mpr ⟨hw0_mem 1, bne_iff_ne.mpr (hw0_pw 1 0 (by decide))⟩,
      h (wVec 0 3), List.mem_filter.mpr ⟨hw0_mem 2, (Bool.and_eq_true _ _).mpr
        ⟨bne_iff_ne.mpr (hw0_pw 2 0 (by decide)), bne_iff_ne.mpr (hw0_pw 2 1 (by decide))⟩⟩,
      h (wVec 0 4), List.mem_filter.mpr ⟨hw0_mem 3, (Bool.and_eq_true _ _).mpr
        ⟨(Bool.and_eq_true _ _).mpr
          ⟨bne_iff_ne.mpr (hw0_pw 3 0 (by decide)), bne_iff_ne.mpr (hw0_pw 3 1 (by decide))⟩,
          bne_iff_ne.mpr (hw0_pw 3 2 (by decide))⟩⟩, rfl⟩
  have hnoext := (List.all_eq_true.mp q5Configs_all_noExt) _ hcfg_mem
  have hw01_2 := ok2_w 0 1 (by decide); rw [hhe0, hhe1] at hw01_2
  have hw02_2 := ok2_w 0 2 (by decide); rw [hhe0, hhe2] at hw02_2
  have hw03_2 := ok2_w 0 3 (by decide); rw [hhe0, hhe3] at hw03_2
  have hw04_2 := ok2_w 0 4 (by decide); rw [hhe0, hhe4] at hw04_2
  dsimp only [q5NoExt] at hnoext
  simp only [Bool.or_eq_true, Bool.not_eq_true', hok_e0, hok_0, hw01_2, hw02_2, hw03_2, hw04_2,
    Bool.true_eq_false, false_or] at hnoext
  have hc12 := wVec_cand_mem_five hh hh_mem (i := 1) (j := 2) (by decide) (by decide)
  rw [hhe1, hhe2] at hc12
  have hc13 := wVec_cand_mem_five hh hh_mem (i := 1) (j := 3) (by decide) (by decide)
  rw [hhe1, hhe3] at hc13
  have hc14 := wVec_cand_mem_five hh hh_mem (i := 1) (j := 4) (by decide) (by decide)
  rw [hhe1, hhe4] at hc14
  have hc23 := wVec_cand_mem_five hh hh_mem (i := 2) (j := 3) (by decide) (by decide)
  rw [hhe2, hhe3] at hc23
  have hc24 := wVec_cand_mem_five hh hh_mem (i := 2) (j := 4) (by decide) (by decide)
  rw [hhe2, hhe4] at hc24
  have hc34 := wVec_cand_mem_five hh hh_mem (i := 3) (j := 4) (by decide) (by decide)
  rw [hhe3, hhe4] at hc34
  have h1 := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hnoext _ hc12) _ hc13) _ hc14
  simp only [Bool.or_eq_true, Bool.not_eq_true', hok_e1, Bool.true_eq_false, false_or] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 _ hc23) _ hc24
  simp only [Bool.or_eq_true, Bool.not_eq_true', hok_e2, Bool.true_eq_false, false_or] at h2
  have h3 := List.all_eq_true.mp h2 _ hc34
  simp [hok_e3, hok_e4] at h3

/-- Exact value $\chi_{td}(Q_5) = 10$. -/
theorem totalDiffChromaticNumber_hypercubeGraph_five :
    totalDiffChromaticNumber (hypercubeGraph 5) = 10 := by
  rw [show (10 : ℕ∞) = ((10 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
  refine ⟨hasTotalDiffLabeling_iff_vertex.mpr ⟨q5Witness, ?_⟩, fun m hm htdl ↦ ?_⟩
  · refine isTotalDiffVertexLabeling_hypercubeGraph_of_check
        (fun v ↦ ?_) (fun v i ↦ ?_) (fun v i j hij ↦ ?_)
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp q5At_bounds _
        (List.mem_range.mpr (boolTupleIdx_five_lt v)))
    · simpa [q5Witness, boolTupleIdx_five_update] using List.all_eq_true.mp
        (List.all_eq_true.mp q5At_adj _ (List.mem_range.mpr (boolTupleIdx_five_lt v)))
        i (List.mem_finRange i)
    · have hlt := boolTupleIdx_five_lt v
      rcases lt_or_ge (boolTupleIdx v) 16 with hlo | hhi
      · simpa [q5Witness, boolTupleIdx_five_update, hij] using List.all_eq_true.mp
          (List.all_eq_true.mp (q5At_tri false i) _ (List.mem_range.mpr hlo))
          j (List.mem_finRange j)
      · have hlt2 : boolTupleIdx v - 16 < 16 := by omega
        have hm16 : boolTupleIdx v - 16 + 16 = boolTupleIdx v := by omega
        simpa [q5Witness, boolTupleIdx_five_update, hij, hm16] using List.all_eq_true.mp
          (List.all_eq_true.mp (q5At_tri true i) _ (List.mem_range.mpr hlt2))
          j (List.mem_finRange j)
  · exact not_hasTotalDiffLabeling_hypercubeGraph_five_nine (htdl.mono (by omega))

end CubeFive

end Papers.arxiv_2107_11706

end
