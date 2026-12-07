module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.MechanismReduction

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Upper-Bound Factor-Revealing Linear Program

This module formalizes Appendix F.3 (`apx:upb_params`, `Main_MS_paper_R1.tex:4815--4866`) of
Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*
(`arXiv:2103.05611v2`), defining the upper-bound factor-revealing linear program
$\overline{\mathcal{L}_U}_{\alpha, q_l, q_h, \mathbb{A}}$ and proving that it upper-bounds the
maximin competitive ratio over $\mathcal{F}_\alpha(w, [q_l, q_h])$.

## Main definitions

* `Papers.arxiv_2103_05611.rUpperRevBound`: uniform revenue ceiling
  $\sup_{0 \le u \le \overline{r}_\alpha(w, q_h)} u \, \overline{H}_\alpha(u \mid (0, 1),
  (w, q_h))$ across $\alpha \in [0, 1]$ (including the $\alpha = 0$ limit $w / (q_h^{-1} - 1)$).
* `Papers.arxiv_2103_05611.lpUpperLeftRhs`, `Papers.arxiv_2103_05611.lpUpperRightRhs`,
  `Papers.arxiv_2103_05611.lpUpperTailRhs`: constraint rows of the upper-bound LP.
* `Papers.arxiv_2103_05611.lpUpperVal`, `Papers.arxiv_2103_05611.lpUpperLeftVal`: optimal
  values of the full and left-only upper-bound linear programs.

## Main results

* `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal`: upper-bound LP
  inequality $\mathcal{R}(\mathcal{P}, \mathcal{F}_\alpha(w, [q_l, q_h])) \le
  \overline{\mathcal{L}_U}_{\alpha, q_l, q_h, \mathbb{A}}$ (`apx:upb_params`).
* `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal`:
  unconditional left-grid upper bound covering the regime $\overline{r}_\alpha(w, q_h) \le w$.

## Formalization notes

* `v2` (`Main_MS_paper_R1.tex:4815--4862`) resolves the `v1` issues in `apx:upb_params` (lower
  limit $a_0 = 0$, upper range $i = N+1 \dots 2N$, simplex indices $j = 1 \dots 2N+1$, and
  parenthesis placement on the tail term). Here `lpUpperVal` covers the full upper-bound LP and
  `lpUpperLeftVal` handles the $\overline{r}_\alpha(w, q_h) \le w$ regime cleanly.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2103_05611

/-! ### Uniform tail revenue ceiling on $[0, \overline{r}_\alpha(w, q_h)]$ -/

/-- Uniform upper bound on $u \, \overline{H}_\alpha(u \mid (0, 1), (w, q))$ over
$0 \le u \le \overline{r}_\alpha(w, q)$, equal to $w / (q^{-1} - 1)$ when $\alpha = 0$ and
attained at $\overline{r}_\alpha(w, q) = w / (\alpha \Gamma_\alpha^{-1}(q))$ when $\alpha > 0$.
-/
def rUpperRevBound (α w q : ℝ) : ℝ :=
  if α = 0 then w / (q⁻¹ - 1)
  else (w / (α * gammaAlphaInv α q)) *
    condSurvivalH α (w / (α * gammaAlphaInv α q)) 0 1 w q

theorem rUpperRevBound_def (α w q : ℝ) :
    rUpperRevBound α w q =
      if α = 0 then w / (q⁻¹ - 1)
      else (w / (α * gammaAlphaInv α q)) *
        condSurvivalH α (w / (α * gammaAlphaInv α q)) 0 1 w q := by
  rfl

theorem rUpperRevBound_nonneg {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ rUpperRevBound α w q := by
  rw [rUpperRevBound_def]
  split_ifs with hα
  · have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
    exact div_nonneg hw.le hqinv.le
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hinv : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    exact mul_nonneg (div_nonneg hw.le (mul_pos hα_pos hinv).le)
      (condSurvivalH_nonneg hα1 hw zero_lt_one hq1.le)

private lemma coe_le_rUpper_iff' {α w q r : ℝ} (hα0 : 0 ≤ α) (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (r : WithTop ℝ) ≤ rUpper α w q ↔ α * gammaAlphaInv α q * r ≤ w := by
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · simp only [rUpper_zero, le_top, gammaAlphaInv_zero_alpha, zero_mul, true_iff]
    exact hw.le
  · have hinv : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    rw [rUpper_of_pos hα, WithTop.coe_le_coe, le_div_iff₀ (mul_pos hα hinv), mul_comm r]

theorem monotoneOn_mul_condSurvivalH_zero_one {α w q r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hr : (r : WithTop ℝ) ≤ rUpper α w q) :
    MonotoneOn (fun t : ℝ ↦ t * condSurvivalH α t 0 1 w q) (Set.Icc 0 r) := by
  have hup := (coe_le_rUpper_iff' hα0 hw hq0 hq1).1 hr
  have hcond : α * r ≤ (w - 0) / gammaAlphaInv α (q / 1) - (1 - α) * 0 := by
    rw [sub_zero, div_one, mul_zero, sub_zero]
    exact (le_div_iff₀ (gammaAlphaInv_pos hq0 hq1)).2 (by linarith)
  exact monotoneOn_mul_condSurvivalH hα0 hα1 hw zero_lt_one hq0 hq1 hcond

theorem mul_condSurvivalH_zero_one_le_rUpperRevBound {α w q u : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hu0 : 0 ≤ u)
    (hu_up : (u : WithTop ℝ) ≤ rUpper α w q) :
    u * condSurvivalH α u 0 1 w q ≤ rUpperRevBound α w q := by
  rw [rUpperRevBound_def]
  split_ifs with hα
  · subst hα
    have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
    have harg : 0 ≤ (q⁻¹ - 1) * (u / w) := mul_nonneg hqinv.le (div_nonneg hu0 hw.le)
    rw [condSurvivalH_zero_one_eq hq0 hu0, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by linarith), ← div_eq_mul_inv]
    have hden : 0 < 1 + (q⁻¹ - 1) * (u / w) := by linarith
    rw [div_le_div_iff₀ hden hqinv]
    have heq : w * (1 + (q⁻¹ - 1) * (u / w)) = w + u * (q⁻¹ - 1) := by field_simp [hw.ne']
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hu_le : u ≤ w / (α * gammaAlphaInv α q) := by
      rwa [rUpper_of_pos hα_pos, WithTop.coe_le_coe] at hu_up
    have hrmax_up : ((w / (α * gammaAlphaInv α q) : ℝ) : WithTop ℝ) ≤ rUpper α w q := by
      rw [rUpper_of_pos hα_pos]
    have hmono := monotoneOn_mul_condSurvivalH_zero_one hα0 hα1 hw hq0 hq1 hrmax_up
    exact hmono ⟨hu0, hu_le⟩ ⟨div_nonneg hw.le
      (mul_pos hα_pos (gammaAlphaInv_pos hq0 hq1)).le, le_rfl⟩ hu_le

/-! ### Grid partition helper on $[0, a_{m}]$ -/

private def gridPiece {M : ℕ} (a : Fin (M + 2) → ℝ) (j : Fin (M + 1)) : Set ℝ :=
  if j = 0 then Set.Icc 0 (a (0 : Fin (M + 1)).succ) else Set.Ioc (a j.castSucc) (a j.succ)

private lemma measurableSet_gridPiece {M : ℕ} (a : Fin (M + 2) → ℝ) (j : Fin (M + 1)) :
    MeasurableSet (gridPiece a j) := by
  dsimp [gridPiece]; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

private lemma gridPiece_subset_Icc {M : ℕ} {a : Fin (M + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 ≤ a 0) (j : Fin (M + 1)) :
    gridPiece a j ⊆ Set.Icc 0 (a j.succ) := by
  intro x hx
  dsimp [gridPiece] at hx
  split_ifs at hx with hj0
  · subst hj0; exact hx
  · have h0j : 0 ≤ a j.castSucc := ha0.trans (ha.monotone (Fin.zero_le _))
    exact ⟨h0j.trans hx.1.le, hx.2⟩

private lemma pairwise_disjoint_gridPiece {M : ℕ} {a : Fin (M + 2) → ℝ} (ha : StrictMono a) :
    Pairwise fun i j : Fin (M + 1) ↦ Disjoint (gridPiece a i) (gridPiece a j) := by
  have hlt_disj {i j : Fin (M + 1)} (hij : i < j) :
      Disjoint (gridPiece a i) (gridPiece a j) := by
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hj0 : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
    have hxi_ub : x ≤ a i.succ := by
      dsimp [gridPiece] at hxi; split_ifs at hxi with hi0
      · subst hi0; exact hxi.2
      · exact hxi.2
    have hxj_lb : a j.castSucc < x := by
      dsimp [gridPiece] at hxj; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)] at hxj
      exact hxj.1
    have hle : a i.succ ≤ a j.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.2 hij)
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt_disj h
  · exact (hlt_disj h).symm

private lemma iUnion_gridPiece_prefix {M : ℕ} {a : Fin (M + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 ≤ a 0) :
    ∀ m : ℕ, 1 ≤ m → ∀ hm : m ≤ M + 1,
      (⋃ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < m), gridPiece a j) =
        Set.Icc 0 (a ⟨m, by omega⟩) := by
  intro m hm1
  induction m with
  | zero => exact absurd hm1 (by omega)
  | succ k ih =>
    intro hk
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.1 hm1) with rfl | hk_pos
    · have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < 1) = {0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_zero]
        omega
      rw [hfilt, Finset.set_biUnion_singleton]
      dsimp [gridPiece]
    · have hk1 : 1 ≤ k := hk_pos
      have hk_le : k ≤ M + 1 := by omega
      let idx : Fin (M + 1) := ⟨k, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < k + 1) =
          insert idx (Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hidx0 : idx ≠ 0 := by simp [Fin.ext_iff, idx]; omega
      have hgp : gridPiece a idx = Set.Ioc (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) := by
        dsimp [gridPiece]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hidx0]
        rfl
      rw [hfilt, Finset.set_biUnion_insert, ih hk1 hk_le, hgp, Set.union_comm]
      have h0k : 0 ≤ a ⟨k, by omega⟩ := ha0.trans (ha.monotone (Fin.zero_le _))
      have hkk1 : a ⟨k, by omega⟩ ≤ a ⟨k + 1, by omega⟩ :=
        ha.monotone (Fin.mk_le_mk.2 (Nat.le_succ k))
      exact Set.Icc_union_Ioc_eq_Icc h0k hkk1

/-! ### Upper-bound LP definitions (`apx:upb_params`) -/

/-- Left-branch constraint RHS ($i = 0 \dots N$) of the upper-bound LP (`apx:upb_params`) on a
price grid `a : Fin (M + 2) → ℝ` with weights `p : Fin (M + 1) → ℝ`. -/
def lpUpperLeftRhs {M : ℕ} (α w ql : ℝ) (a : Fin (M + 2) → ℝ) (p : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) : ℝ :=
  (1 / a i.castSucc) * ∑ j : Fin (M + 1),
    if j ≤ i then a j.succ * p j
    else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql * p j

theorem lpUpperLeftRhs_def {M : ℕ} (α w ql : ℝ) (a : Fin (M + 2) → ℝ) (p : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    lpUpperLeftRhs α w ql a p i =
      (1 / a i.castSucc) * ∑ j : Fin (M + 1),
        if j ≤ i then a j.succ * p j
        else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql * p j := by
  rfl

/-- Right-branch constraint RHS ($i = N + 1 + k$ for $k = 0 \dots N - 1$) of the upper-bound LP
(`apx:upb_params`). -/
def lpUpperRightRhs {N : ℕ} (α w qh : ℝ) (a p : Fin (2 * N + 2) → ℝ) (k : Fin N) : ℝ :=
  let ik : Fin (2 * N + 2) := ⟨N + 1 + k.1, by omega⟩
  (1 / (a ik * condSurvivalH α (a ik) 0 1 w qh)) *
    ∑ j : Fin (2 * N + 2),
      if hj : j.1 < N + 1 + k.1 then
        let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
        a j1 * condSurvivalH α (a j1) 0 1 w qh * p j
      else 0

theorem lpUpperRightRhs_def {N : ℕ} (α w qh : ℝ) (a p : Fin (2 * N + 2) → ℝ) (k : Fin N) :
    lpUpperRightRhs α w qh a p k =
      let ik : Fin (2 * N + 2) := ⟨N + 1 + k.1, by omega⟩
      (1 / (a ik * condSurvivalH α (a ik) 0 1 w qh)) *
        ∑ j : Fin (2 * N + 2),
          if hj : j.1 < N + 1 + k.1 then
            let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
            a j1 * condSurvivalH α (a j1) 0 1 w qh * p j
          else 0 := by
  rfl

/-- Tail constraint RHS ($i = 2N + 1$) of the upper-bound LP (`apx:upb_params`), matching
`Main_MS_paper_R1.tex:4857` (fixing `v1` `l. 3232`) and unifying finite/infinite
$\overline{r}_\alpha(w, q_h)$ via `rUpperRevBound`. -/
def lpUpperTailRhs {N : ℕ} (α w qh : ℝ) (a p : Fin (2 * N + 2) → ℝ) : ℝ :=
  let il : Fin (2 * N + 2) := Fin.last (2 * N + 1)
  (1 / (a il * condSurvivalH α (a il) 0 1 w qh)) *
    ((∑ j : Fin (2 * N + 2),
      if hj : j.1 < 2 * N + 1 then
        let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
        a j1 * condSurvivalH α (a j1) 0 1 w qh * p j
      else 0) +
     rUpperRevBound α w qh * p il)

theorem lpUpperTailRhs_def {N : ℕ} (α w qh : ℝ) (a p : Fin (2 * N + 2) → ℝ) :
    lpUpperTailRhs α w qh a p =
      let il : Fin (2 * N + 2) := Fin.last (2 * N + 1)
      (1 / (a il * condSurvivalH α (a il) 0 1 w qh)) *
        ((∑ j : Fin (2 * N + 2),
          if hj : j.1 < 2 * N + 1 then
            let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
            a j1 * condSurvivalH α (a j1) 0 1 w qh * p j
          else 0) +
         rUpperRevBound α w qh * p il) := by
  rfl

/-- Optimal value $\overline{\mathcal{L}_U}_{\alpha, q_l, q_h, \mathbb{A}}$ of the repaired
upper-bound LP (`apx:upb_params`). -/
def lpUpperVal {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ p : Fin (2 * N + 2) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
    (∀ i : Fin (N + 1),
      c ≤ lpUpperLeftRhs α w ql
        (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
    (∀ k : Fin N, c ≤ lpUpperRightRhs α w qh a p k) ∧
    c ≤ lpUpperTailRhs α w qh a p}

theorem lpUpperVal_def {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) :
    lpUpperVal α w ql qh a =
      sSup {c : ℝ | ∃ p : Fin (2 * N + 2) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
        (∀ i : Fin (N + 1),
          c ≤ lpUpperLeftRhs α w ql
            (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
            (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
        (∀ k : Fin N, c ≤ lpUpperRightRhs α w qh a p k) ∧
        c ≤ lpUpperTailRhs α w qh a p} := by
  rfl

/-- Left-only upper-bound LP value on `[a 0, w]` (covering any $\overline{r}_\alpha(w, q_h)$
including $\overline{r}_\alpha(w, q_h) \le w$). -/
def lpUpperLeftVal {N : ℕ} (α w ql : ℝ) (a : Fin (N + 2) → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ p : Fin (N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
    ∀ i : Fin (N + 1), c ≤ lpUpperLeftRhs α w ql a p i}

theorem lpUpperLeftVal_def {N : ℕ} (α w ql : ℝ) (a : Fin (N + 2) → ℝ) :
    lpUpperLeftVal α w ql a =
      sSup {c : ℝ | ∃ p : Fin (N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
        ∀ i : Fin (N + 1), c ≤ lpUpperLeftRhs α w ql a p i} := by
  rfl

/-! ### Soundness proofs for the upper-bound LPs -/

private lemma lpUpperLeftRhs_bddAbove {M : ℕ} {α w ql : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (_hql0 : 0 < ql) (hql1 : ql < 1) {a : Fin (M + 2) → ℝ} (ha : StrictMono a)
    (ha0 : 0 < a 0) (haw : a (Fin.last (M + 1)) = w)
    {p : Fin (M + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) (i : Fin (M + 1)) :
    lpUpperLeftRhs α w ql a p i ≤ w / a 0 := by
  rw [lpUpperLeftRhs_def]
  have hai_pos : 0 < a i.castSucc := ha0.trans_le (ha.monotone (Fin.zero_le _))
  have ha0_le_i : a 0 ≤ a i.castSucc := ha.monotone (Fin.zero_le _)
  have hsum_le :
      (∑ j : Fin (M + 1),
        if j ≤ i then a j.succ * p j
        else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql * p j) ≤ w := by
    calc
      (∑ j : Fin (M + 1),
        if j ≤ i then a j.succ * p j
        else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql * p j)
        ≤ ∑ j : Fin (M + 1), w * p j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with hji
            · refine mul_le_mul_of_nonneg_right ?_ (hp0 j)
              exact (ha.monotone (Fin.le_last _)).trans_eq haw
            · have hi1 : a i.succ < w :=
                (ha (Fin.succ_lt_succ_iff.2 (lt_of_not_ge hji))).trans_le
                  ((ha.monotone (Fin.le_last _)).trans_eq haw)
              have hcond : condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql ≤ 1 :=
                condSurvivalH_le_left hα1 hi1 zero_lt_one hql1.le
              have haj_nn : 0 ≤ a j.castSucc :=
                ha0.le.trans (ha.monotone (Fin.zero_le _))
              have haj_w : a j.castSucc ≤ w :=
                (ha.monotone (Fin.le_last _)).trans_eq haw
              have hcoef : a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql ≤ w :=
                (mul_le_of_le_one_right haj_nn hcond).trans haj_w
              exact mul_le_mul_of_nonneg_right hcoef (hp0 j)
      _ = w * ∑ j : Fin (M + 1), p j := (Finset.mul_sum _ _ _).symm
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left hp1 hw.le
      _ = w := mul_one w
  calc
    (1 / a i.castSucc) * _ ≤ (1 / a i.castSucc) * w :=
      mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hai_pos.le)
    _ = w / a i.castSucc := by ring
    _ ≤ w / a 0 := div_le_div_of_nonneg_left hw.le ha0 ha0_le_i

private lemma worstCaseRatio_le_lpUpperLeftRhs {M : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (M + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w ql ≤ a 0)
    (haw : a (Fin.last (M + 1)) = w) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    (i : Fin (M + 1)) :
    worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
      lpUpperLeftRhs α w ql a (fun j ↦ (Ψ (gridPiece a j)).toReal) i := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have ha0 : 0 < a 0 := (rLower_pos hα1 hw hql0 (hqlh.trans_lt hqh1).le).trans_le harl
  let r : ℝ := a i.castSucc
  have hr_lo : rLower α w ql ≤ r := harl.trans (ha.monotone (Fin.zero_le _))
  have hr_w : r < w := (ha (Fin.castSucc_lt_last _)).trans_eq haw
  have hr0 : 0 < r := ha0.trans_le (ha.monotone (Fin.zero_le _))
  rw [worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨ hα0 hα1 hw hql0 hqlh hqh1]
  have hcr_le :=
    ((le_worstCaseRatio_reducedDistSetInterval_iff hΨ hα0 hα1 hw hql0 hqlh hqh1).1 le_rfl).1
      r hr_lo hr_w
  refine hcr_le.trans ?_
  rw [lpUpperLeftRhs_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hr0.le)
  let f : ℝ → ℝ := fun u ↦ if u < r then u else u * condSurvivalH α u r 1 w ql
  have hint_wdf := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hql0 (hqlh.trans_lt hqh1)
    ((mem_reducedParamSet_iff).2 ⟨hr_lo, Or.inl hr_w⟩)
  have hint_full : Integrable (fun u ↦ u * survival (worstCaseDistF α r w ql) u) Ψ :=
    integrable_mul_survival hΨ hint_wdf.1.1 hint_wdf.1.2.1
  have hf_eq : ∀ u ∈ Set.Icc 0 w, f u = u * survival (worstCaseDistF α r w ql) u := by
    intro u hu
    dsimp [f]
    split_ifs with hur
    · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hr_w hql0
        (hqlh.trans_lt hqh1).le hur.le, mul_one]
    · rcases eq_or_lt_of_le (not_lt.1 hur) with rfl | hru
      · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hr_w hql0
          (hqlh.trans_lt hqh1).le le_rfl, condSurvivalH_self]
      · rw [survival_worstCaseDistF_of_lt_mid hα1 hr0.le hr_w hql0
          (hqlh.trans_lt hqh1).le hru hu.2]
  have hint_Icc : IntegrableOn f (Set.Icc 0 w) Ψ :=
    hint_full.integrableOn.congr_fun (fun u hu ↦ (hf_eq u hu).symm) measurableSet_Icc
  have hsplit_lr :
      ∫ u in Set.Ico 0 r, u ∂Ψ + ∫ u in Set.Icc r w, u * condSurvivalH α u r 1 w ql ∂Ψ =
        ∫ u in Set.Icc 0 w, f u ∂Ψ := by
    have hdisj : Disjoint (Set.Ico 0 r) (Set.Icc r w) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2.1
    rw [← Set.Ico_union_Icc_eq_Icc hr0.le hr_w.le,
      setIntegral_union hdisj measurableSet_Icc
        (hint_Icc.mono_set (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr_w.le)))
        (hint_Icc.mono_set (Set.Icc_subset_Icc_left hr0.le))]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
      dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h]
    · refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.not_gt]
  have hunion_w : (⋃ j : Fin (M + 1), gridPiece a j) = Set.Icc 0 w := by
    have hfilt : Finset.univ.filter (fun j : Fin (M + 1) ↦ j.1 < M + 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
    have hiU := iUnion_gridPiece_prefix ha ha0.le (M + 1) (Nat.succ_pos M) le_rfl
    rw [hfilt] at hiU
    simp only [Finset.mem_univ, Set.iUnion_true] at hiU
    exact hiU.trans (by rw [← haw]; rfl)
  rw [hsplit_lr, ← hunion_w]
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))), MeasurableSet (gridPiece a j) :=
    fun j _ ↦ measurableSet_gridPiece a j
  have hdisj_gp : Set.Pairwise (↑(Finset.univ : Finset (Fin (M + 1))))
      (Disjoint on gridPiece a) := fun x _ y _ hxy ↦ pairwise_disjoint_gridPiece ha hxy
  have hint_gp : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
      IntegrableOn f (gridPiece a j) Ψ := fun j _ ↦
    hint_Icc.mono_set ((gridPiece_subset_Icc ha ha0.le j).trans
      (Set.Icc_subset_Icc_right ((ha.monotone (Fin.le_last _)).trans_eq haw)))
  have hbi : ∫ u in ⋃ j : Fin (M + 1), gridPiece a j, f u ∂Ψ =
      ∑ j : Fin (M + 1), ∫ u in gridPiece a j, f u ∂Ψ := by
    have hbi' := integral_biUnion_finset Finset.univ hmeas hdisj_gp hint_gp
    simpa only [Finset.mem_univ, Set.iUnion_true] using hbi'
  rw [hbi]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hconst_int (B : ℝ) (hB : ∀ u ∈ gridPiece a j, f u ≤ B) :
      ∫ u in gridPiece a j, f u ∂Ψ ≤ B * (Ψ (gridPiece a j)).toReal := by
    have hc : ∫ _ in gridPiece a j, B ∂Ψ = B * (Ψ (gridPiece a j)).toReal := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (hint_gp j (Finset.mem_univ j))
      (integrable_const B).integrableOn (measurableSet_gridPiece a j) hB
  split_ifs with hji
  · refine hconst_int (a j.succ) fun u hu ↦ ?_
    have hu_icc := gridPiece_subset_Icc ha ha0.le j hu
    have hu_ub : u ≤ a j.succ := hu_icc.2
    dsimp [f]
    split_ifs with hur
    · exact hu_ub
    · have hcond : condSurvivalH α u r 1 w ql ≤ 1 :=
        condSurvivalH_le_left hα1 hr_w zero_lt_one (hqlh.trans_lt hqh1).le
      exact (mul_le_of_le_one_right hu_icc.1 hcond).trans hu_ub
  · have hij : i < j := lt_of_not_ge hji
    have hi1_w : a i.succ < w :=
      (ha (Fin.succ_lt_succ_iff.2 hij)).trans_le ((ha.monotone (Fin.le_last _)).trans_eq haw)
    have hri1 : r < a i.succ := ha Fin.castSucc_lt_succ
    refine hconst_int (a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql)
      fun u hu ↦ ?_
    have hj0 : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
    have hu_ioc : u ∈ Set.Ioc (a j.castSucc) (a j.succ) := by
      dsimp [gridPiece] at hu; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at hu
    have hij_cast : a i.succ ≤ a j.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.2 hij)
    have hru : r < u := hri1.trans_le (hij_cast.trans hu_ioc.1.le)
    have hu_w : u ≤ w := hu_ioc.2.trans ((ha.monotone (Fin.le_last _)).trans_eq haw)
    have hu0 : 0 ≤ u := (ha0.le.trans (ha.monotone (Fin.zero_le _))).trans hu_ioc.1.le
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hru.not_gt]
    have hstep1 : u * condSurvivalH α u r 1 w ql ≤ u * condSurvivalH α u (a i.succ) 1 w ql :=
      mul_le_mul_of_nonneg_left
        (condSurvivalH_mono_left hα1 hri1.le hi1_w hql0 (hqlh.trans_lt hqh1).le
          (hij_cast.trans hu_ioc.1.le) hu_w) hu0
    have hinv : 0 < gammaAlphaInv α ql := gammaAlphaInv_pos hql0 (hqlh.trans_lt hqh1)
    have hcond_anti : (w - a i.succ) / gammaAlphaInv α (ql / 1) - (1 - α) * a i.succ ≤
        α * a i.succ := by
      have hr_ai1 : rLower α w ql ≤ a i.succ := hr_lo.trans hri1.le
      have hmul := mul_le_mul_of_nonneg_right hr_ai1 (add_pos hinv zero_lt_one).le
      rw [rLower_def, div_mul_cancel₀ _ (add_pos hinv zero_lt_one).ne'] at hmul
      rw [div_one]
      have hdiv : (w - a i.succ) / gammaAlphaInv α ql ≤ a i.succ :=
        (div_le_iff₀ hinv).2 (by linarith)
      linarith
    have hanti := antitoneOn_mul_condSurvivalH hα0 hα1 hi1_w zero_lt_one hql0
      (hqlh.trans_lt hqh1) le_rfl hcond_anti
    have hstep2 : u * condSurvivalH α u (a i.succ) 1 w ql ≤
        a j.castSucc * condSurvivalH α (a j.castSucc) (a i.succ) 1 w ql :=
      hanti hij_cast (hij_cast.trans hu_ioc.1.le) hu_ioc.1.le
    exact hstep1.trans hstep2

/-- Unconditional left-only upper bound on `[a 0, w]` covering any $\overline{r}_\alpha(w, q_h)$
(including the regime $\overline{r}_\alpha(w, q_h) \le w$). -/
theorem maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal {N : ℕ} {α w ql qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (N + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w ql ≤ a 0)
    (haw : a (Fin.last (N + 1)) = w) :
    maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
      lpUpperLeftVal α w ql a := by
  have ha0 : 0 < a 0 := (rLower_pos hα1 hw hql0 (hqlh.trans_lt hqh1).le).trans_le harl
  have hne_mech : mechSet.Nonempty := ⟨Measure.dirac 0, dirac_mem_mechSet le_rfl⟩
  have hbdd : BddAbove {c : ℝ | ∃ p : Fin (N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      ∀ i : Fin (N + 1), c ≤ lpUpperLeftRhs α w ql a p i} := by
    refine ⟨w / a 0, ?_⟩
    rintro c ⟨p, hp0, hp1, hle⟩
    exact (hle 0).trans
      (lpUpperLeftRhs_bddAbove hα1 hw hql0 (hqlh.trans_lt hqh1) ha ha0 haw hp0 hp1 0)
  rw [maximinRatio_def]
  refine csSup_le (hne_mech.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  have : IsProbabilityMeasure Ψ := hΨ.1
  let p : Fin (N + 1) → ℝ := fun j ↦ (Ψ (gridPiece a j)).toReal
  have hp0 : ∀ j, 0 ≤ p j := fun _ ↦ ENNReal.toReal_nonneg
  have hp1 : ∑ j : Fin (N + 1), p j ≤ 1 := by
    have hdisj := pairwise_disjoint_gridPiece ha
    have hsum : ∑ j : Fin (N + 1), Ψ (gridPiece a j) = Ψ (⋃ j, gridPiece a j) := by
      rw [measure_iUnion hdisj (measurableSet_gridPiece a), tsum_fintype]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Ψ _), hsum, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  refine le_csSup hbdd ⟨p, hp0, hp1, fun i ↦
    worstCaseRatio_le_lpUpperLeftRhs hα0 hα1 hw hql0 hqlh hqh1 ha harl haw hΨ i⟩

private lemma worstCaseRatio_le_right_integral_sum {N : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha_up : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh)
    {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {m : ℕ} (hm_lo : N + 1 ≤ m) (hm_hi : m ≤ 2 * N + 1)
    (ham : w ≤ a ⟨m, by omega⟩) :
    let rm := a ⟨m, by omega⟩
    (1 / (rm * condSurvivalH α rm 0 1 w qh)) *
        ∫ u in Set.Icc 0 rm, u * condSurvivalH α u 0 1 w qh ∂Ψ ≤
      (1 / (rm * condSurvivalH α rm 0 1 w qh)) *
        ∑ j : Fin (2 * N + 2),
          if hj : j.1 < m then
            let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
            a j1 * condSurvivalH α (a j1) 0 1 w qh * (Ψ (gridPiece a ⟨j.1, by omega⟩)).toReal
          else 0 := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  let rm : ℝ := a ⟨m, by omega⟩
  have hrm_up : (rm : WithTop ℝ) ≤ rUpper α w qh :=
    (WithTop.coe_le_coe.2 (ha.monotone (Fin.mk_le_mk.2 hm_hi))).trans ha_up
  have hH_pos : 0 < rm * condSurvivalH α rm 0 1 w qh :=
    mul_pos (hw.trans_le ham) (condSurvivalH_pos hα1 hw zero_lt_one (hql0.trans_le hqlh) hqh1.le)
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hH_pos.le)
  let g : ℝ → ℝ := fun u ↦ u * condSurvivalH α u 0 1 w qh
  have hmem_wdf := worstCaseDistF_mem_alphaRegularDistSet hα1 hw (hql0.trans_le hqlh) hqh1
    ((mem_reducedParamSet_iff).2 ⟨(rLower_lt_w hw (hql0.trans_le hqlh) hqh1).le.trans ham,
      Or.inr hrm_up⟩)
  have hint_full : Integrable (fun u ↦ u * survival (worstCaseDistF α rm w qh) u) Ψ :=
    integrable_mul_survival hΨ hmem_wdf.1.1 hmem_wdf.1.2.1
  have hint_Icc : IntegrableOn g (Set.Icc 0 rm) Ψ := by
    refine hint_full.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Icc
    dsimp [g]; rw [survival_worstCaseDistF_of_ge_le hα1 hw ham (hql0.trans_le hqlh) hqh1.le hu.2]
  have hm1 : 1 ≤ m := by omega
  have hunion : (⋃ j ∈ Finset.univ.filter (fun j : Fin (2 * N + 1) ↦ j.1 < m),
      gridPiece a j) = Set.Icc 0 rm :=
    iUnion_gridPiece_prefix ha ha0.le m hm1 hm_hi
  rw [← hunion]
  let F : Finset (Fin (2 * N + 1)) := Finset.univ.filter (fun j : Fin (2 * N + 1) ↦ j.1 < m)
  have hint_gp : ∀ j ∈ F, IntegrableOn g (gridPiece a j) Ψ := fun j hj ↦ by
    have hj_lt : j.1 < m := (Finset.mem_filter.1 hj).2
    have hsub : gridPiece a j ⊆ Set.Icc 0 rm :=
      (gridPiece_subset_Icc ha ha0.le j).trans
        (Set.Icc_subset_Icc_right (ha.monotone (Fin.mk_le_mk.2 hj_lt)))
    exact hint_Icc.mono_set hsub
  have hbi : ∫ u in ⋃ j ∈ F, gridPiece a j, g u ∂Ψ = ∑ j ∈ F, ∫ u in gridPiece a j, g u ∂Ψ :=
    integral_biUnion_finset F (fun j _ ↦ measurableSet_gridPiece a j)
      (fun x _ y _ hxy ↦ pairwise_disjoint_gridPiece ha hxy) hint_gp
  rw [hbi]
  have hmono := monotoneOn_mul_condSurvivalH_zero_one hα0 hα1 hw
    (hql0.trans_le hqlh) hqh1 hrm_up
  have hsum_F : ∑ j ∈ F, ∫ u in gridPiece a j, g u ∂Ψ ≤
      ∑ j ∈ F, a j.succ * condSurvivalH α (a j.succ) 0 1 w qh * (Ψ (gridPiece a j)).toReal := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j.1 < m := (Finset.mem_filter.1 hj).2
    have haj1_rm : a j.succ ≤ rm := ha.monotone (Fin.mk_le_mk.2 hj_lt)
    have hB : ∀ u ∈ gridPiece a j, g u ≤ g (a j.succ) := fun u hu ↦ by
      have hu_icc := gridPiece_subset_Icc ha ha0.le j hu
      exact hmono ⟨hu_icc.1, hu_icc.2.trans haj1_rm⟩
        ⟨ha0.le.trans (ha.monotone (Fin.zero_le _)), haj1_rm⟩ hu_icc.2
    have hc : ∫ _ in gridPiece a j, g (a j.succ) ∂Ψ =
        g (a j.succ) * (Ψ (gridPiece a j)).toReal := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (hint_gp j hj) (integrable_const _).integrableOn
      (measurableSet_gridPiece a j) hB
  refine hsum_F.trans_eq ?_
  rw [Finset.sum_filter]
  symm
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last (2 * N + 1)).1 < m) := by simp [Fin.val_last]; omega
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc]
  split_ifs with hj
  · have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * N + 2)) = j.succ := Fin.ext rfl
    have h2 : (⟨j.1, by omega⟩ : Fin (2 * N + 1)) = j := Fin.ext rfl
    rw [h1, h2]
  · rfl

/-- Main soundness theorem for the upper-bound LP (`apx:upb_params` repaired): for any
`N : ℕ`, `0 ≤ α ≤ 1`, `0 < w`, `0 < ql ≤ qh < 1`, and strictly increasing price grid
`a : Fin (2 * N + 2) → ℝ` with $\underline{r}_\alpha(w, q_l) \le a_0$, $a_{N+1} = w$, and
$a_{2N+1} \le \overline{r}_\alpha(w, q_h)$,
$$\mathcal{R}(\mathcal{P}, \mathcal{F}_\alpha(w, [q_l, q_h])) \le
\overline{\mathcal{L}_U}_{\alpha, q_l, q_h, \mathbb{A}}.$$ -/
theorem maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal {N : ℕ} {α w ql qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w ql ≤ a 0)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) :
    maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
      lpUpperVal α w ql qh a := by
  have ha0 : 0 < a 0 := (rLower_pos hα1 hw hql0 (hqlh.trans_lt hqh1).le).trans_le harl
  let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
  have haL_mono : StrictMono aL := fun x y hxy ↦ ha (Fin.mk_lt_mk.2 hxy)
  have haL_0 : rLower α w ql ≤ aL 0 := harl
  have haL_last : aL (Fin.last (N + 1)) = w := by simpa [aL, Fin.last] using haw
  have haL0 : 0 < aL 0 := ha0
  have hbdd : BddAbove {c : ℝ | ∃ p : Fin (2 * N + 2) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin (N + 1), lpUpperLeftRhs α w ql aL (fun j ↦ p ⟨j.1, by omega⟩) i ≥ c) ∧
      (∀ k : Fin N, c ≤ lpUpperRightRhs α w qh a p k) ∧
      c ≤ lpUpperTailRhs α w qh a p} := by
    refine ⟨w / aL 0, ?_⟩
    rintro c ⟨p, hp0, hp1, hL, _, _⟩
    have hpL1 : ∑ j : Fin (N + 1), p ⟨j.1, by omega⟩ ≤ 1 := by
      have hsub : ∑ j : Fin (N + 1), p ⟨j.1, by omega⟩ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * N + 2) ↦ j.1 < N + 1), p j := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
          (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      rw [hsub]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ ↦ hp0 j)).trans hp1
    exact (hL 0).trans (lpUpperLeftRhs_bddAbove hα1 hw hql0 (hqlh.trans_lt hqh1)
      haL_mono haL0 haL_last (fun j ↦ hp0 _) hpL1 0)
  have hne_mech : mechSet.Nonempty := ⟨Measure.dirac 0, dirac_mem_mechSet le_rfl⟩
  rw [maximinRatio_def]
  refine csSup_le (hne_mech.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  have : IsProbabilityMeasure Ψ := hΨ.1
  let tailSet : Set ℝ :=
    {u : ℝ | a (Fin.last (2 * N + 1)) < u ∧ (u : WithTop ℝ) ≤ rUpper α w qh}
  let p : Fin (2 * N + 2) → ℝ := fun j ↦
    if hj : j.1 < 2 * N + 1 then (Ψ (gridPiece a ⟨j.1, hj⟩)).toReal
    else (Ψ tailSet).toReal
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by dsimp [p]; split_ifs <;> exact ENNReal.toReal_nonneg
  have hp1 : ∑ j : Fin (2 * N + 2), p j ≤ 1 := by
    let S : Fin (2 * N + 2) → Set ℝ := fun j ↦
      if hj : j.1 < 2 * N + 1 then gridPiece a ⟨j.1, hj⟩ else tailSet
    have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦ by
      dsimp [S]; split_ifs
      · exact measurableSet_gridPiece a _
      · rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · have hts : tailSet = Set.Ioi (a (Fin.last (2 * N + 1))) := by ext u; simp [tailSet]
          rw [hts]; exact measurableSet_Ioi
        · have hts : tailSet = Set.Ioc (a (Fin.last (2 * N + 1)))
              (w / (α * gammaAlphaInv α qh)) := by
            ext u; simp [tailSet, rUpper_of_pos hα_pos, WithTop.coe_le_coe]
          rw [hts]; exact measurableSet_Ioc
    have hS_disj : Pairwise fun i j : Fin (2 * N + 2) ↦ Disjoint (S i) (S j) := by
      intro i j hij
      dsimp [S]
      split_ifs with hi hj hj
      · exact pairwise_disjoint_gridPiece ha fun h ↦ hij (Fin.ext (Fin.mk.inj h))
      · rw [Set.disjoint_left]
        intro u hui hut
        have hui' := gridPiece_subset_Icc ha ha0.le ⟨i.1, hi⟩ hui
        have hle := hui'.2.trans (ha.monotone (Fin.le_last _))
        exact hut.1.not_ge hle
      · rw [Set.disjoint_right]
        intro u huj hut
        have huj' := gridPiece_subset_Icc ha ha0.le ⟨j.1, hj⟩ huj
        have hle := huj'.2.trans (ha.monotone (Fin.le_last _))
        exact hut.1.not_ge hle
      · exfalso; apply hij; ext; omega
    have hp_eq : ∀ j, p j = (Ψ (S j)).toReal := fun j ↦ by dsimp [p, S]; split_ifs <;> rfl
    simp_rw [hp_eq]
    have hsum : ∑ j : Fin (2 * N + 2), Ψ (S j) = Ψ (⋃ j, S j) := by
      rw [measure_iUnion hS_disj hS_meas, tsum_fintype]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Ψ _), hsum, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hp_lt : ∀ {j : Fin (2 * N + 2)} (hj : j.1 < 2 * N + 1),
      p j = (Ψ (gridPiece a ⟨j.1, hj⟩)).toReal := fun {j} hj ↦ by
    dsimp [p]; split_ifs; rfl
  have hpL_eq : (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) =
      fun j : Fin (N + 1) ↦ (Ψ (gridPiece aL j)).toReal := by
    ext j
    have hj_lt : (⟨j.1, by omega⟩ : Fin (2 * N + 2)).1 < 2 * N + 1 :=
      Nat.lt_of_lt_of_le j.isLt (by omega)
    rw [hp_lt hj_lt]
    congr 2
    dsimp [gridPiece, aL]
    by_cases hj0 : j = 0
    · have h0' : (⟨j.1, by have := j.isLt; omega⟩ : Fin (2 * N + 1)) = 0 := by
        ext; simp [hj0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0' h, ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
      refine congrArg (Set.Icc 0) (congrArg a (Fin.ext ?_))
      simp [Nat.mod_eq_of_lt (by omega : 1 < N + 2),
        Nat.mod_eq_of_lt (by omega : 1 < 2 * N + 2)]
    · have h0' : (⟨j.1, by have := j.isLt; omega⟩ : Fin (2 * N + 1)) ≠ 0 := by
        intro h; apply hj0; ext; simpa using congrArg Fin.val h
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0', ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
  refine le_csSup ?_ ⟨p, hp0, hp1, ?_, ?_, ?_⟩
  · convert hbdd using 4
  · intro i
    rw [hpL_eq]
    exact worstCaseRatio_le_lpUpperLeftRhs hα0 hα1 hw hql0 hqlh hqh1 haL_mono haL_0 haL_last hΨ i
  · intro k
    have hΨ_red := worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨ hα0 hα1 hw hql0 hqlh hqh1
    have hrm_lo : w ≤ a ⟨N + 1 + k.1, by omega⟩ := by
      rw [← haw]
      exact ha.monotone (Fin.mk_le_mk.2 (Nat.le_add_right _ _))
    have hrm_up : (a ⟨N + 1 + k.1, by omega⟩ : WithTop ℝ) ≤ rUpper α w qh :=
      (WithTop.coe_le_coe.2 (ha.monotone (Fin.le_last _))).trans ha_up
    have hcr := ((le_worstCaseRatio_reducedDistSetInterval_iff hΨ hα0 hα1 hw hql0 hqlh hqh1).1
      le_rfl).2 (a ⟨N + 1 + k.1, by omega⟩) hrm_lo hrm_up
    rw [← hΨ_red] at hcr
    refine hcr.trans ((worstCaseRatio_le_right_integral_sum hα0 hα1 hw hql0 hqlh hqh1 ha ha0
      ha_up hΨ (Nat.le_add_right _ _) (by omega) hrm_lo).trans_eq ?_)
    rw [lpUpperRightRhs_def]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs with hj
    · rw [hp_lt (by have := k.isLt; omega)]
    · rfl
  · have hΨ_red := worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨ hα0 hα1 hw hql0 hqlh hqh1
    have hrl_lo : w ≤ a (Fin.last (2 * N + 1)) := by
      rw [← haw]
      exact ha.monotone (Fin.mk_le_mk.2 (by omega))
    have hcr := ((le_worstCaseRatio_reducedDistSetInterval_iff hΨ hα0 hα1 hw hql0 hqlh hqh1).1
      le_rfl).2 (a (Fin.last (2 * N + 1))) hrl_lo ha_up
    rw [← hΨ_red] at hcr
    refine hcr.trans ?_
    have hsum_le := worstCaseRatio_le_right_integral_sum hα0 hα1 hw hql0 hqlh hqh1 ha ha0 ha_up
      hΨ (m := 2 * N + 1) (by omega) le_rfl hrl_lo
    rw [lpUpperTailRhs_def]
    have hH_pos : 0 < a (Fin.last (2 * N + 1)) *
        condSurvivalH α (a (Fin.last (2 * N + 1))) 0 1 w qh :=
      mul_pos (hw.trans_le hrl_lo)
        (condSurvivalH_pos hα1 hw zero_lt_one (hql0.trans_le hqlh) hqh1.le)
    have htail_nn : 0 ≤ rUpperRevBound α w qh * p (Fin.last (2 * N + 1)) :=
      mul_nonneg (rUpperRevBound_nonneg hα0 hα1 hw (hql0.trans_le hqlh) hqh1) (hp0 _)
    refine hsum_le.trans ?_
    have hsum_eq :
        (∑ j : Fin (2 * N + 2),
          if hj : j.1 < 2 * N + 1 then
            a ⟨j.1 + 1, by omega⟩ * condSurvivalH α (a ⟨j.1 + 1, by omega⟩) 0 1 w qh *
              (Ψ (gridPiece a ⟨j.1, by omega⟩)).toReal
          else 0) =
        (∑ j : Fin (2 * N + 2),
          if hj : j.1 < 2 * N + 1 then
            a ⟨j.1 + 1, by omega⟩ * condSurvivalH α (a ⟨j.1 + 1, by omega⟩) 0 1 w qh * p j
          else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [hp_lt hj]
      · rfl
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn)
      (one_div_nonneg.2 hH_pos.le)

/-- Singleton-$q$ specialization of `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal`. -/
theorem maximinRatio_alphaRegularDistSet_singleton_le_lpUpperVal {N : ℕ} {α w q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w q ≤ a 0)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) :
    maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ lpUpperVal α w q q a := by
  simpa [Set.Icc_self] using
    maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal hα0 hα1 hw hq0 le_rfl hq1 ha harl haw ha_up

/-- Witness weights on `Fin (M + 1)` realizing the left upper-bound LP inequalities for any
mechanism `Ψ ∈ mechSet`. -/
theorem exists_weights_worstCaseRatio_le_lpUpperLeftRhs {M : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (M + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w ql ≤ a 0)
    (haw : a (Fin.last (M + 1)) = w) {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    ∃ p : Fin (M + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      ∀ i : Fin (M + 1),
        worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
          lpUpperLeftRhs α w ql a p i := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  let p : Fin (M + 1) → ℝ := fun j ↦ (Ψ (gridPiece a j)).toReal
  refine ⟨p, fun _ ↦ ENNReal.toReal_nonneg, ?_,
    fun i ↦ worstCaseRatio_le_lpUpperLeftRhs hα0 hα1 hw hql0 hqlh hqh1 ha harl haw hΨ i⟩
  have hsum : ∑ j : Fin (M + 1), Ψ (gridPiece a j) = Ψ (⋃ j, gridPiece a j) := by
    rw [measure_iUnion (pairwise_disjoint_gridPiece ha) (measurableSet_gridPiece a), tsum_fintype]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Ψ _), hsum, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Witness weights on `Fin (2 * N + 1)` realizing both the left and right upper-bound LP
inequalities (at grid points $a_{N+1}, \dots, a_{2N}$) for any mechanism `Ψ ∈ mechSet`. -/
theorem exists_weights_worstCaseRatio_le_lpUpperBounds {N : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (harl : rLower α w ql ≤ a 0)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh)
    {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) :
    ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin (N + 1),
        worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
          lpUpperLeftRhs α w ql (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
            (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
      (∀ k : Fin N,
        let mk : Fin (2 * N + 2) := ⟨N + 1 + k.1, by omega⟩
        worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) ≤
          (1 / (a mk * condSurvivalH α (a mk) 0 1 w qh)) *
            ∑ j : Fin (2 * N + 1),
              if j.1 < N + 1 + k.1 then
                a j.succ * condSurvivalH α (a j.succ) 0 1 w qh * p j
              else 0) := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have ha0 : 0 < a 0 := (rLower_pos hα1 hw hql0 (hqlh.trans_lt hqh1).le).trans_le harl
  let p : Fin (2 * N + 1) → ℝ := fun j ↦ (Ψ (gridPiece a j)).toReal
  have hp1 : ∑ j : Fin (2 * N + 1), p j ≤ 1 := by
    have hsum : ∑ j : Fin (2 * N + 1), Ψ (gridPiece a j) = Ψ (⋃ j, gridPiece a j) := by
      rw [measure_iUnion (pairwise_disjoint_gridPiece ha) (measurableSet_gridPiece a), tsum_fintype]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Ψ _), hsum, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  refine ⟨p, fun _ ↦ ENNReal.toReal_nonneg, hp1, ?_, ?_⟩
  · let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
    have haL_mono : StrictMono aL := fun x y hxy ↦ ha (Fin.mk_lt_mk.2 hxy)
    have haL_last : aL (Fin.last (N + 1)) = w := by simpa [aL, Fin.last] using haw
    have hpL_eq : (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) =
        fun j : Fin (N + 1) ↦ (Ψ (gridPiece aL j)).toReal := by
      ext j; dsimp [p]; congr 2; dsimp [gridPiece, aL]
      by_cases hj0 : j = 0
      · have h0' : (⟨j.1, by have := j.isLt; omega⟩ : Fin (2 * N + 1)) = 0 := by
          ext; simp [hj0]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0' h, ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
        refine congrArg (Set.Icc 0) (congrArg a (Fin.ext ?_))
        simp [Nat.mod_eq_of_lt (by omega : 1 < N + 2),
          Nat.mod_eq_of_lt (by omega : 1 < 2 * N + 2)]
      · have h0' : (⟨j.1, by have := j.isLt; omega⟩ : Fin (2 * N + 1)) ≠ 0 := by
          intro h; apply hj0; ext; simpa using congrArg Fin.val h
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0', ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
    intro i; rw [hpL_eq]
    exact worstCaseRatio_le_lpUpperLeftRhs hα0 hα1 hw hql0 hqlh hqh1 haL_mono harl haL_last hΨ i
  · intro k
    have hΨ_red := worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨ hα0 hα1 hw hql0 hqlh hqh1
    have hrm_lo : w ≤ a ⟨N + 1 + k.1, by omega⟩ := by
      rw [← haw]; exact ha.monotone (Fin.mk_le_mk.2 (Nat.le_add_right _ _))
    have hrm_up : (a ⟨N + 1 + k.1, by omega⟩ : WithTop ℝ) ≤ rUpper α w qh :=
      (WithTop.coe_le_coe.2 (ha.monotone (Fin.le_last _))).trans ha_up
    have hcr := ((le_worstCaseRatio_reducedDistSetInterval_iff hΨ hα0 hα1 hw hql0 hqlh hqh1).1
      le_rfl).2 (a ⟨N + 1 + k.1, by omega⟩) hrm_lo hrm_up
    rw [← hΨ_red] at hcr
    refine hcr.trans ((worstCaseRatio_le_right_integral_sum hα0 hα1 hw hql0 hqlh hqh1 ha ha0
      ha_up hΨ (Nat.le_add_right _ _) (by omega) hrm_lo).trans_eq ?_)
    dsimp only
    refine congrArg _ ?_
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last (2 * N + 1)).1 < N + 1 + k.1) := by
      simp [Fin.val_last]; have := k.isLt; omega
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc]
    split_ifs with hj
    · have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * N + 2)) = j.succ := Fin.ext rfl
      have h2 : (⟨j.1, by omega⟩ : Fin (2 * N + 1)) = j := Fin.ext rfl
      rw [h1, h2]
    · rfl

end Papers.arxiv_2103_05611
