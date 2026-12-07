module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.UpperBoundLP

/-!
# Factor-Revealing Linear Programs for Randomized Mechanisms

This module formalizes the factor-revealing lower-bound linear programs (`eq:small-LP`,
`eq:small-LP-2`) and their Part (i) soundness and mechanism-attainment theorems (`thm:LB_LP` (i),
`thm:LB_LP_robust` (i)) from Sections 5.1, 6, and Appendices E–F (`apx:LP_q`) of Amine Allouah,
Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point* (`arXiv:2103.05611v2`).
Constructive $O(1/\sqrt{N})$ convergence (Part (ii)) is proved in `RandomizedLPConvergence.lean`.

## Main definitions and results

* `Papers.arxiv_2103_05611.lpLowerLeftRhs`, `Papers.arxiv_2103_05611.lpLowerRightRhs`,
  `Papers.arxiv_2103_05611.lpLowerTailRhs`, `Papers.arxiv_2103_05611.lpLowerVal`,
  `Papers.arxiv_2103_05611.lpLowerValTail`: constraint rows and optimal values of the lower-bound
  LPs (with and without the tail constraint).
* `Papers.arxiv_2103_05611.lpLowerVal_sub_trunc_le_maximinRatio_Icc`,
  `Papers.arxiv_2103_05611.lpLowerVal_sub_trunc_le_maximinRatio_singleton`: repaired soundness
  bounds accounting for $0 < a_0 \le \underline{r}_\alpha(w, q_l)$, $a_{2N+1} \le
  \overline{r}_\alpha(w, q_h)$ when $w < \overline{r}_\alpha(w, q_h)$, $p_{2N} \ge 0$, and the
  truncation penalty when $a_{2N+1} < \overline{r}_\alpha(w, q_h)$.
* `Papers.arxiv_2103_05611.exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc`,
  `Papers.arxiv_2103_05611.exists_discreteMech_lpLowerValTail_le_worstCaseRatio_singleton`,
  `Papers.arxiv_2103_05611.lpLowerValTail_le_maximinRatio_Icc`,
  `Papers.arxiv_2103_05611.lpLowerValTail_le_maximinRatio_singleton`: attaining feasible discrete
  mechanisms in $\mathcal{P}_{\mathbb{A}}$ and zero-penalty lower bounds restoring `lpLowerTailRhs`.

## Formalization notes

* In `eq:small-LP` (`Main_MS_paper_R1.tex:1811--1814`), `thm:LB_LP` (i) (`l. 1818--1824`),
  `eq:small-LP-2` (`l. 2055--2060`), and `thm:LB_LP_robust` (i) (`l. 2064--2070`), `v2` includes
  $p_{2N} \ge 0$, while Part (i) still omits: (a) $a_0 \le \underline{r}_\alpha(w, q_l)$ so
  $[\underline{r}_\alpha(w, q_l), a_0)$ is covered; (b) $a_{2N+1} \le \overline{r}_\alpha(w, q_h)$
  when $w < \overline{r}_\alpha(w, q_h)$; (c) unified `0..2N+1` grid indexing (as in
  `thm:LB_LP_robust` (ii) at `l. 2071` and Appendix F at `l. 4292`); and (d) the tail constraint
  (`lpLowerTailRhs`) or right-tail truncation penalty $1/(q_h(1+(q_h^{-1}-1)(a_{2N+1}/w)))$,
  without which $\underline{\mathcal{L}}$ can exceed the maximin ratio (`Errata.lean`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2103_05611

/-! ### Factor-revealing lower-bound LP definitions (`eq:small-LP`, `eq:small-LP-2`) -/

/-- Left-branch constraint RHS ($i = 0 \dots M$) of the factor-revealing lower-bound LP on a
price grid `a : Fin (M + 2) → ℝ` with weights `p : Fin (M + 1) → ℝ`. -/
def lpLowerLeftRhs {M : ℕ} (α w ql : ℝ) (a : Fin (M + 2) → ℝ) (p : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) : ℝ :=
  (1 / a i.succ) * ∑ j : Fin (M + 1),
    if j ≤ i then a j.castSucc * p j
    else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.castSucc) 1 w ql * p j

theorem lpLowerLeftRhs_def {M : ℕ} (α w ql : ℝ) (a : Fin (M + 2) → ℝ) (p : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    lpLowerLeftRhs α w ql a p i =
      (1 / a i.succ) * ∑ j : Fin (M + 1),
        if j ≤ i then a j.castSucc * p j
        else a j.castSucc * condSurvivalH α (a j.castSucc) (a i.castSucc) 1 w ql * p j := by rfl

/-- Right-branch constraint RHS ($i = N + 1 + k$ for $k = 0 \dots N - 1$) of the
factor-revealing lower-bound LP on `a : Fin (2 * N + 2) → ℝ`. -/
def lpLowerRightRhs {N : ℕ} (α w qh : ℝ) (a : Fin (2 * N + 2) → ℝ)
    (p : Fin (2 * N + 1) → ℝ) (k : Fin N) : ℝ :=
  let i1 : Fin (2 * N + 2) := ⟨N + 1 + k.1 + 1, by omega⟩
  (1 / (a i1 * condSurvivalH α (a i1) 0 1 w qh)) *
    ∑ j : Fin (2 * N + 1),
      if j.1 ≤ N + 1 + k.1 then
        a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j
      else 0

theorem lpLowerRightRhs_def {N : ℕ} (α w qh : ℝ) (a : Fin (2 * N + 2) → ℝ)
    (p : Fin (2 * N + 1) → ℝ) (k : Fin N) :
    lpLowerRightRhs α w qh a p k =
      let i1 : Fin (2 * N + 2) := ⟨N + 1 + k.1 + 1, by omega⟩
      (1 / (a i1 * condSurvivalH α (a i1) 0 1 w qh)) *
        ∑ j : Fin (2 * N + 1),
          if j.1 ≤ N + 1 + k.1 then
            a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j
          else 0 := by rfl

/-- Repaired tail constraint RHS bounding all $r \in [a_{2N+1}, \overline{r}_\alpha(w, q_h)]$
using the uniform ceiling `rUpperRevBound`. -/
def lpLowerTailRhs {N : ℕ} (α w qh : ℝ) (a : Fin (2 * N + 2) → ℝ)
    (p : Fin (2 * N + 1) → ℝ) : ℝ :=
  (1 / rUpperRevBound α w qh) *
    ∑ j : Fin (2 * N + 1), a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j

theorem lpLowerTailRhs_def {N : ℕ} (α w qh : ℝ) (a : Fin (2 * N + 2) → ℝ)
    (p : Fin (2 * N + 1) → ℝ) :
    lpLowerTailRhs α w qh a p =
      (1 / rUpperRevBound α w qh) *
        ∑ j : Fin (2 * N + 1),
          a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j := by rfl

/-- Factor-revealing lower-bound LP value $\underline{\mathcal{L}}_{\alpha, q_l, q_h, \mathbb{A}}$
on a $(2N + 2)$-point grid (`eq:small-LP`, `eq:small-LP-2` with $p_j \ge 0$ for all $j$). -/
def lpLowerVal {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
    (∀ i : Fin (N + 1),
      c ≤ lpLowerLeftRhs α w ql
        (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
    (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k)}

theorem lpLowerVal_def {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) :
    lpLowerVal α w ql qh a =
      sSup {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
        (∀ i : Fin (N + 1),
          c ≤ lpLowerLeftRhs α w ql
            (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
            (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
        (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k)} := by rfl

/-- Tail-repaired factor-revealing lower-bound LP value on a $(2N + 2)$-point grid, augmented
with `lpLowerTailRhs` whenever $a_{2N+1} < \overline{r}_\alpha(w, q_h)$. -/
def lpLowerValTail {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
    (∀ i : Fin (N + 1),
      c ≤ lpLowerLeftRhs α w ql
        (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
    (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k) ∧
    ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
      c ≤ lpLowerTailRhs α w qh a p)}

theorem lpLowerValTail_def {N : ℕ} (α w ql qh : ℝ) (a : Fin (2 * N + 2) → ℝ) :
    lpLowerValTail α w ql qh a =
      sSup {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
        (∀ i : Fin (N + 1),
          c ≤ lpLowerLeftRhs α w ql
            (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
            (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
        (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k) ∧
        ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
          c ≤ lpLowerTailRhs α w qh a p)} := by rfl

private lemma sum_prefix_eq_sum_filter {N : ℕ} (f : Fin (2 * N + 1) → ℝ) :
    ∑ j : Fin (N + 1), f ⟨j.1, by omega⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * N + 1) ↦ j.1 < N + 1), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
    (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_prefix_le_sum {N : ℕ} {p : Fin (2 * N + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) :
    ∑ j : Fin (N + 1), p ⟨j.1, by omega⟩ ≤ 1 := by
  rw [sum_prefix_eq_sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ ↦ hp0 j)).trans hp1

private lemma qh_le_condSurvivalH {α w qh u : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hqh0 : 0 < qh) (hqh1 : qh ≤ 1) (hu0 : 0 ≤ u) (huw : u ≤ w) :
    qh ≤ condSurvivalH α u 0 1 w qh := by
  have hanti := condSurvivalH_antitoneOn hα1 hw zero_lt_one hqh1 hu0 hw.le huw
  dsimp only at hanti; rwa [condSurvivalH_right hw zero_lt_one hqh0] at hanti

/-- At the last left-grid constraint `Fin.last M`, every index `j : Fin (M + 1)` satisfies
`j ≤ Fin.last M`, simplifying `lpLowerLeftRhs` to `(1 / w) * ∑ j, a j.castSucc * p j`. -/
theorem lpLowerLeftRhs_last_eq {M : ℕ} (α w ql : ℝ) {a : Fin (M + 2) → ℝ}
    (haw : a (Fin.last (M + 1)) = w) (p : Fin (M + 1) → ℝ) :
    lpLowerLeftRhs α w ql a p (Fin.last M) =
      (1 / w) * ∑ j : Fin (M + 1), a j.castSucc * p j := by
  rw [lpLowerLeftRhs_def]
  have hlast : a (Fin.last M).succ = w := by rw [← haw]; exact congrArg a (Fin.ext rfl)
  have hsum : ∑ j : Fin (M + 1),
      (if j ≤ Fin.last M then a j.castSucc * p j
       else a j.castSucc * condSurvivalH α (a j.castSucc) (a (Fin.last M).castSucc) 1 w ql *
         p j) = ∑ j : Fin (M + 1), a j.castSucc * p j :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_last j) h
  rw [hlast, hsum]

/-- At the last right-grid constraint `k = N - 1`, `lpLowerRightRhs` normalizes by
`a_{2N+1} * H_α(a_{2N+1} | 0, 1, w, q_h)` and sums over `j ≤ 2N`. -/
theorem lpLowerRightRhs_last_eq {N : ℕ} (hn : 0 < N) (α w qh : ℝ)
    (a : Fin (2 * N + 2) → ℝ) (p : Fin (2 * N + 1) → ℝ) :
    lpLowerRightRhs α w qh a p ⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      (1 / (a (Fin.last (2 * N + 1)) *
        condSurvivalH α (a (Fin.last (2 * N + 1))) 0 1 w qh)) *
      ∑ j : Fin (2 * N + 1),
        (if j.1 ≤ 2 * N then a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j
         else 0) := by
  rw [lpLowerRightRhs_def]
  have hi1 : (⟨N + 1 + (⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin N).1 + 1, by omega⟩ :
      Fin (2 * N + 2)) = Fin.last (2 * N + 1) := Fin.ext (by simp; omega)
  have h2N : N + 1 + (⟨N - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin N).1 = 2 * N := by simp; omega
  dsimp only; simp_rw [hi1, h2N]

private lemma sum_right_cond_nonneg {N : ℕ} {α w qh : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hqh1 : qh ≤ 1) {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 ≤ a 0)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (m : ℕ) :
    0 ≤ ∑ j : Fin (2 * N + 1),
      (if j.1 ≤ m then a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j else 0) :=
  Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (ha0.trans (ha.monotone (Fin.zero_le _)))
        (condSurvivalH_nonneg hα1 hw zero_lt_one hqh1)) (hp0 j)
    · exact le_rfl

private lemma lpLowerLeftRhs_last_le_one {M : ℕ} {α w ql : ℝ} (hw : 0 < w)
    {a : Fin (M + 2) → ℝ} (ha : StrictMono a) (haw : a (Fin.last (M + 1)) = w)
    {p : Fin (M + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) :
    lpLowerLeftRhs α w ql a p (Fin.last M) ≤ 1 := by
  rw [lpLowerLeftRhs_last_eq α w ql haw p]
  have hle_w : ∑ j : Fin (M + 1), a j.castSucc * p j ≤ ∑ j : Fin (M + 1), w * p j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ((ha.monotone (Fin.le_last _)).trans_eq haw) (hp0 j)
  exact (mul_le_mul_of_nonneg_left hle_w (one_div_nonneg.2 hw.le)).trans
    ((by rw [← Finset.mul_sum]; field_simp [hw.ne'] : (1 / w) * ∑ j, w * p j = ∑ j, p j).le.trans
      hp1)

theorem lpLowerVal_bddAbove {N : ℕ} {α w ql qh : ℝ} (hw : 0 < w)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (haw : a ⟨N + 1, by omega⟩ = w) :
    BddAbove {c : ℝ | ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin (N + 1),
        c ≤ lpLowerLeftRhs α w ql
          (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
          (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
      (∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k)} := by
  refine ⟨1, ?_⟩
  rintro c ⟨p, hp0, hp1, hL, _⟩
  exact (hL (Fin.last N)).trans (lpLowerLeftRhs_last_le_one hw
    (fun x y hxy ↦ ha (Fin.mk_lt_mk.2 hxy)) (by simpa [Fin.last] using haw)
    (fun j ↦ hp0 _) (sum_prefix_le_sum hp0 hp1))

theorem lpLowerVal_nonneg {N : ℕ} {α w ql qh : ℝ} (hw : 0 < w)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (haw : a ⟨N + 1, by omega⟩ = w) :
    0 ≤ lpLowerVal α w ql qh a := by
  rw [lpLowerVal_def]
  refine le_csSup (lpLowerVal_bddAbove hw ha haw) ⟨0, fun _ ↦ le_rfl, by simp,
    fun _ ↦ by rw [lpLowerLeftRhs_def]; simp, fun _ ↦ by rw [lpLowerRightRhs_def]; simp⟩

theorem lpLowerValTail_le_lpLowerVal {N : ℕ} {α w ql qh : ℝ} (hw : 0 < w)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (haw : a ⟨N + 1, by omega⟩ = w) :
    lpLowerValTail α w ql qh a ≤ lpLowerVal α w ql qh a := by
  rw [lpLowerValTail_def, lpLowerVal_def]
  refine csSup_le ⟨0, 0, fun _ ↦ le_rfl, by simp,
    fun _ ↦ by rw [lpLowerLeftRhs_def]; simp, fun _ ↦ by rw [lpLowerRightRhs_def]; simp,
    fun _ ↦ by rw [lpLowerTailRhs_def]; simp⟩ ?_
  rintro c ⟨p, hp0, hp1, hL, hR, _⟩
  exact le_csSup (lpLowerVal_bddAbove hw ha haw) ⟨p, hp0, hp1, hL, hR⟩

/-! ### Soundness of the lower-bound LPs (`thm:LB_LP` (i), `thm:LB_LP_robust` (i)) -/

private lemma exists_grid_interval {m : ℕ} {a : Fin (m + 2) → ℝ}
    {r : ℝ} (hr_lo : a 0 ≤ r) (hr_hi : r < a (Fin.last (m + 1))) :
    ∃ i : Fin (m + 1), a i.castSucc ≤ r ∧ r < a i.succ := by
  let S : Finset (Fin (m + 2)) := Finset.univ.filter (fun j ↦ a j ≤ r)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr_lo⟩⟩
  let j₀ : Fin (m + 2) := S.max' hS
  have hj₀_le : a j₀ ≤ r := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
  have hj₀_ne : j₀ ≠ Fin.last (m + 1) := fun h ↦ by linarith [h ▸ hj₀_le]
  have hj₀_lt : j₀.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j₀.isLt)
    (fun h ↦ hj₀_ne (Fin.ext (by simpa [Fin.val_last] using h)))
  refine ⟨⟨j₀.1, hj₀_lt⟩, (Fin.ext rfl : (⟨j₀.1, hj₀_lt⟩ : Fin (m + 1)).castSucc = j₀).symm ▸
    hj₀_le, ?_⟩
  by_contra! hle
  have hval := Fin.le_iff_val_le_val.1 (Finset.le_max' S (⟨j₀.1, hj₀_lt⟩ : Fin (m + 1)).succ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
  change j₀.1 + 1 ≤ j₀.1 at hval; omega

private def extendWeights {n : ℕ} (p : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  fun j ↦ if hj : j.1 < n + 1 then
    if j.1 = 0 then p 0 + (1 - ∑ m, p m) else p ⟨j.1, hj⟩
  else 0

private lemma extendWeights_nonneg {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) (j : Fin (n + 2)) :
    0 ≤ extendWeights p j := by
  dsimp [extendWeights]; split_ifs <;> [linarith [hp0 0]; exact hp0 _; exact le_rfl]

private lemma extendWeights_last_eq_zero {n : ℕ} (p : Fin (n + 1) → ℝ) :
    extendWeights p (Fin.last (n + 1)) = 0 := by
  dsimp [extendWeights]; split_ifs with h <;> [simp at h; rfl]

private lemma extendWeights_sum_eq_one {n : ℕ} (p : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 2), extendWeights p j = 1 := by
  rw [Fin.sum_univ_castSucc, extendWeights_last_eq_zero, add_zero, Fin.sum_univ_succ]
  have h0 : extendWeights p (0 : Fin (n + 1)).castSucc = p 0 + (1 - ∑ m, p m) := by
    simp [extendWeights]
  have hsucc : ∀ k : Fin n, extendWeights p k.succ.castSucc = p k.succ := fun k ↦ by
    have _hlt : k.1 + 1 < n + 1 := k.succ.isLt
    dsimp [extendWeights]; split_ifs; exact congrArg p (Fin.ext rfl)
  rw [h0]; simp_rw [hsucc]; rw [Fin.sum_univ_succ p]; ring

private lemma le_extendWeights_castSucc {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp1 : ∑ j, p j ≤ 1) (j : Fin (n + 1)) : p j ≤ extendWeights p j.castSucc := by
  dsimp [extendWeights]; split_ifs with h1 h2
  · have : j = 0 := Fin.ext h2; subst this; linarith
  · exact le_of_eq (congrArg p (Fin.ext rfl))
  · exact absurd j.isLt h1

private lemma expectedRevenue_discreteMech_extendWeights_ge {n : ℕ}
    {a : Fin (n + 2) → ℝ} (ha0 : 0 ≤ a 0) (ha : StrictMono a)
    {p : Fin (n + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1) (μ : Measure ℝ) :
    ∑ j : Fin (n + 1), p j * (a j.castSucc * survival μ (a j.castSucc)) ≤
      expectedRevenue (discreteMech a (extendWeights p)) μ := by
  rw [expectedRevenue_discreteMech (extendWeights_nonneg hp0 hp1)]
  conv_rhs => rw [Fin.sum_univ_castSucc, extendWeights_last_eq_zero, zero_mul, add_zero]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_extendWeights_castSucc hp1 j) ?_
  exact mul_nonneg (ha0.trans (ha.monotone (Fin.zero_le _))) (survival_nonneg μ _)

private lemma competitiveRatio_discreteMech_worstCaseDistF_lt_ge {N : ℕ} {α w ql : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hql1 : ql < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0) (haw : a ⟨N + 1, by omega⟩ = w)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    {r : ℝ} (hrl : rLower α w ql ≤ r) (hrw : r < w)
    {i : Fin (N + 1)} (hi_lo : a ⟨i.1, by omega⟩ ≤ r) (hi_hi : r < a ⟨i.1 + 1, by omega⟩) :
    lpLowerLeftRhs α w ql (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i ≤
      competitiveRatio (discreteMech a (extendWeights p)) (worstCaseDistF α r w ql) := by
  have hr0 : 0 < r := (rLower_pos hα1 hw hql0 hql1.le).trans_le hrl
  have hopt : oracleOpt (worstCaseDistF α r w ql) = r := by
    rw [oracleOpt_worstCaseDistF hα0 hα1 hw hql0 hql1 (mem_reducedParamSet_iff.2 ⟨hrl, Or.inl hrw⟩)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hrw h
  rw [competitiveRatio_def, hopt]
  conv_rhs => rw [div_eq_mul_inv, mul_comm, ← one_div r]
  have hrev := expectedRevenue_discreteMech_extendWeights_ge ha0.le ha hp0 hp1
    (worstCaseDistF α r w ql)
  let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
  let pL : Fin (N + 1) → ℝ := fun j ↦ p ⟨j.1, by omega⟩
  have haL_lt_w : ∀ j : Fin (N + 1), aL j.castSucc < w := fun j ↦ by
    rw [← haw]; exact ha (Fin.mk_lt_mk.2 j.isLt)
  have hsum_L : ∑ j : Fin (N + 1), (if j ≤ i then aL j.castSucc * pL j
        else aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql * pL j) ≤
      ∑ j : Fin (2 * N + 1),
        p j * (a j.castSucc * survival (worstCaseDistF α r w ql) (a j.castSucc)) := by
    have hbij := sum_prefix_eq_sum_filter (fun j : Fin (2 * N + 1) ↦
      p j * (a j.castSucc * survival (worstCaseDistF α r w ql) (a j.castSucc)))
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
      (hbij.symm ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
        mul_nonneg (hp0 j) (mul_nonneg (ha0.le.trans (ha.monotone (Fin.zero_le _)))
          (survival_nonneg _ _)))
    have haj_nn : 0 ≤ aL j.castSucc := ha0.le.trans (ha.monotone (Fin.zero_le _))
    split_ifs with hji
    · change aL j.castSucc * pL j ≤
        pL j * (aL j.castSucc * survival (worstCaseDistF α r w ql) (aL j.castSucc))
      have haj_le_r : aL j.castSucc ≤ r := (ha.monotone (Fin.mk_le_mk.2 hji)).trans hi_lo
      rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hql0 hql1.le haj_le_r, mul_one]
      ring_nf; exact le_rfl
    · change aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql * pL j ≤
        pL j * (aL j.castSucc * survival (worstCaseDistF α r w ql) (aL j.castSucc))
      have hr_lt_aj : r < aL j.castSucc :=
        hi_hi.trans_le (ha.monotone (Fin.mk_le_mk.2 (lt_of_not_ge hji)))
      rw [survival_worstCaseDistF_of_lt_mid hα1 hr0.le hrw hql0 hql1.le hr_lt_aj (haL_lt_w j).le]
      have hcond := condSurvivalH_mono_left hα1 hi_lo hrw hql0 hql1.le hr_lt_aj.le (haL_lt_w j).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcond haj_nn) (hp0 _)).trans_eq
        (by ring)
  have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), (if j ≤ i then aL j.castSucc * pL j
      else aL j.castSucc * condSurvivalH α (aL j.castSucc) (aL i.castSucc) 1 w ql * pL j) :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (ha0.le.trans (ha.monotone (Fin.zero_le _))) (hp0 _)
      · exact mul_nonneg (mul_nonneg (ha0.le.trans (ha.monotone (Fin.zero_le _)))
          (condSurvivalH_nonneg hα1 (haL_lt_w i) zero_lt_one hql1.le)) (hp0 _)
  rw [lpLowerLeftRhs_def]
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hr0 hi_hi.le) hsum_nn).trans
    (mul_le_mul_of_nonneg_left (hsum_L.trans hrev) (one_div_nonneg.2 hr0.le))

private lemma competitiveRatio_discreteMech_worstCaseDistF_eq_w_ge {N : ℕ} {α w ql qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0) (haw : a ⟨N + 1, by omega⟩ = w)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (hwu : (w : WithTop ℝ) ≤ rUpper α w qh) :
    lpLowerLeftRhs α w ql (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) (Fin.last N) ≤
      competitiveRatio (discreteMech a (extendWeights p)) (worstCaseDistF α w w qh) := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hopt : oracleOpt (worstCaseDistF α w w qh) = w * qh := by
    rw [oracleOpt_worstCaseDistF hα0 hα1 hw hqh0 hqh1
        (mem_reducedParamSet_iff.2 ⟨(rLower_lt_w hw hqh0 hqh1).le, Or.inr hwu⟩),
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl w), condSurvivalH_right hw zero_lt_one hqh0]
  rw [competitiveRatio_def, hopt]
  conv_rhs => rw [div_eq_mul_inv, mul_comm, ← one_div (w * qh)]
  have hrev := expectedRevenue_discreteMech_extendWeights_ge ha0.le ha hp0 hp1
    (worstCaseDistF α w w qh)
  let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
  let pL : Fin (N + 1) → ℝ := fun j ↦ p ⟨j.1, by omega⟩
  change lpLowerLeftRhs α w ql aL pL (Fin.last N) ≤ _
  rw [lpLowerLeftRhs_last_eq α w ql (by simpa [aL, Fin.last] using haw) pL,
    show (1 / w) * ∑ j : Fin (N + 1), aL j.castSucc * pL j =
      (1 / (w * qh)) * ∑ j : Fin (N + 1), pL j * (aL j.castSucc * qh) by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hw.ne', hqh0.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 (mul_pos hw hqh0).le)
  have hbij := sum_prefix_eq_sum_filter (fun j : Fin (2 * N + 1) ↦
    p j * (a j.castSucc * survival (worstCaseDistF α w w qh) (a j.castSucc)))
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) ((hbij.symm ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
      mul_nonneg (hp0 j) (mul_nonneg (ha0.le.trans (ha.monotone (Fin.zero_le _)))
        (survival_nonneg _ _))).trans hrev)
  change pL j * (aL j.castSucc * qh) ≤
    pL j * (aL j.castSucc * survival (worstCaseDistF α w w qh) (aL j.castSucc))
  have haj_nn : 0 ≤ aL j.castSucc := ha0.le.trans (ha.monotone (Fin.zero_le _))
  have haj_le_w : aL j.castSucc ≤ w := by rw [← haw]; exact ha.monotone (Fin.mk_le_mk.2 j.isLt.le)
  rw [survival_worstCaseDistF_of_ge_le hα1 hw le_rfl hqh0 hqh1.le haj_le_w]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (qh_le_condSurvivalH hα1 hw hqh0 hqh1.le haj_nn haj_le_w) haj_nn) (hp0 _)

private lemma competitiveRatio_discreteMech_worstCaseDistF_right_ge {N : ℕ} {α w qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hqh0 : 0 < qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    {r : ℝ} (hwr : w ≤ r) (hru : (r : WithTop ℝ) ≤ rUpper α w qh)
    {m : ℕ} (_hm_hi : m ≤ 2 * N) (hmr : a ⟨m, by omega⟩ ≤ r) :
    (1 / (r * condSurvivalH α r 0 1 w qh)) * ∑ j : Fin (2 * N + 1),
        (if j.1 ≤ m then a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j else 0) ≤
      competitiveRatio (discreteMech a (extendWeights p)) (worstCaseDistF α r w qh) := by
  have hopt : oracleOpt (worstCaseDistF α r w qh) = r * condSurvivalH α r 0 1 w qh := by
    rw [oracleOpt_worstCaseDistF hα0 hα1 hw hqh0 hqh1
        (mem_reducedParamSet_iff.2 ⟨(rLower_lt_w hw hqh0 hqh1).le.trans hwr, Or.inr hru⟩),
      ite_eq_right_iff.mpr fun h ↦ absurd hwr (not_le.2 h)]
  rw [competitiveRatio_def, hopt]
  conv_rhs => rw [div_eq_mul_inv, mul_comm, ← one_div (r * condSurvivalH α r 0 1 w qh)]
  have hH_pos : 0 < r * condSurvivalH α r 0 1 w qh :=
    mul_pos (hw.trans_le hwr) (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (expectedRevenue_discreteMech_extendWeights_ge ha0.le ha hp0 hp1
      (worstCaseDistF α r w qh))) (one_div_nonneg.2 hH_pos.le)
  split_ifs with hj
  · have hle : a j.castSucc ≤ r :=
      (ha.monotone (Fin.mk_le_mk.2 (show j.castSucc.1 ≤ m from hj))).trans hmr
    rw [survival_worstCaseDistF_of_ge_le hα1 hw hwr hqh0 hqh1.le hle]; ring_nf; exact le_rfl
  · exact mul_nonneg (hp0 j)
      (mul_nonneg (ha0.le.trans (ha.monotone (Fin.zero_le _))) (survival_nonneg _ _))

private lemma lpLower_le_competitiveRatio_of_le_last {N : ℕ} {α w ql qh c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha0_le : a 0 ≤ rLower α w ql) (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (hL : ∀ i : Fin (N + 1),
      c ≤ lpLowerLeftRhs α w ql
        (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i)
    (hR : ∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k)
    {μ : Measure ℝ}
    (hμ : (∃ r, (rLower α w ql ≤ r ∧ r < w) ∧ μ = worstCaseDistF α r w ql) ∨
      (∃ r, (w ≤ r ∧ (r : WithTop ℝ) ≤ rUpper α w qh ∧ r ≤ a (Fin.last (2 * N + 1))) ∧
        μ = worstCaseDistF α r w qh)) :
    c ≤ competitiveRatio (discreteMech a (extendWeights p)) μ := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hql1 : ql < 1 := hqlh.trans_lt hqh1
  rcases hμ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · let aL : Fin (N + 2) → ℝ := fun m ↦ a ⟨m.1, by omega⟩
    have hr_last : r < aL (Fin.last (N + 1)) :=
      hr.2.trans_eq (by simpa [aL, Fin.last] using haw.symm)
    obtain ⟨i, hi_lo, hi_hi⟩ := exists_grid_interval (a := aL) (ha0_le.trans hr.1) hr_last
    exact (hL i).trans (competitiveRatio_discreteMech_worstCaseDistF_lt_ge hα0 hα1 hw hql0 hql1 ha
      ha0 haw hp0 hp1 hr.1 hr.2 hi_lo hi_hi)
  · rcases eq_or_lt_of_le hr.1 with rfl | hwr
    · exact (hL (Fin.last N)).trans (competitiveRatio_discreteMech_worstCaseDistF_eq_w_ge hα0 hα1 hw
        hql0 hqlh hqh1 ha ha0 haw hp0 hp1 hr.2.1)
    · have hwu : (w : WithTop ℝ) < rUpper α w qh := (WithTop.coe_lt_coe.2 hwr).trans_le hr.2.1
      have hn : 0 < N := Nat.pos_of_ne_zero fun hn0 ↦ by
        subst hn0
        have : a (Fin.last 1) = w := (congrArg a (Fin.ext rfl)).trans haw
        linarith [hr.2.2]
      have hba : (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh := ha_up hwu
      rcases lt_or_ge r (a (Fin.last (2 * N + 1))) with hrb | hbr
      · obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        let aR' : Fin (N' + 2) → ℝ := fun m ↦ a ⟨N + 1 + m.1, by omega⟩
        have hr0' : aR' 0 ≤ r := by
          rw [show aR' 0 = w from (congrArg a (Fin.ext (by simp))).trans haw]; exact hr.1
        have hrl' : r < aR' (Fin.last (N' + 1)) := by
          rw [show aR' (Fin.last (N' + 1)) = a (Fin.last (2 * N + 1)) from
            congrArg a (Fin.ext (by simp; omega))]
          exact hrb
        obtain ⟨k', hk'_lo, hk'_hi⟩ := exists_grid_interval (a := aR') hr0' hrl'
        let k : Fin N := ⟨k'.1, by omega⟩
        let i1 : Fin (2 * N + 2) := ⟨N + 1 + k.1 + 1, by omega⟩
        have hr_le_i1 : r ≤ a i1 :=
          (congrArg a (Fin.ext (by dsimp [i1, k, aR']; omega)) : a i1 = aR' k'.succ) ▸ hk'_hi.le
        have hH_le := monotoneOn_mul_condSurvivalH_zero_one hα0 hα1 hw hqh0 hqh1
          ((WithTop.coe_le_coe.2 (ha.monotone (Fin.le_last _))).trans hba)
          ⟨(hw.trans hwr).le, hr_le_i1⟩ ⟨(hw.trans hwr).le.trans hr_le_i1, le_rfl⟩ hr_le_i1
        have hH_pos := mul_pos (hw.trans hwr)
          (condSurvivalH_pos (v := r) hα1 hw zero_lt_one hqh0 hqh1.le)
        refine (hR k).trans (le_trans ?_
          (competitiveRatio_discreteMech_worstCaseDistF_right_ge hα0 hα1 hw hqh0 hqh1 ha ha0 hp0
            hp1 hwr.le hr.2.1 (m := N + 1 + k.1) (by omega) hk'_lo))
        rw [lpLowerRightRhs_def]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hH_pos hH_le)
          (sum_right_cond_nonneg hα1 hw hqh1.le ha ha0.le hp0 (N + 1 + k.1))
      · have hreq : r = a (Fin.last (2 * N + 1)) := le_antisymm hr.2.2 hbr
        subst hreq
        have hk_rhs := (hR ⟨N - 1, by omega⟩).trans_eq (lpLowerRightRhs_last_eq hn α w qh a p)
        exact hk_rhs.trans (competitiveRatio_discreteMech_worstCaseDistF_right_ge hα0 hα1 hw hqh0
          hqh1 ha ha0 hp0 hp1 hwr.le hr.2.1 le_rfl (ha.monotone (Fin.mk_le_mk.2 (by omega))))

private lemma lpLower_le_worstCaseRatio_of_right_tail {N : ℕ} {α w ql qh c pen : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha0_le : a 0 ≤ rLower α w ql) (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh)
    {p : Fin (2 * N + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (hL : ∀ i : Fin (N + 1),
      c ≤ lpLowerLeftRhs α w ql
        (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
        (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i)
    (hR : ∀ k : Fin N, c ≤ lpLowerRightRhs α w qh a p k) (hpen : 0 ≤ pen)
    (hTail : ∀ r : ℝ, a (Fin.last (2 * N + 1)) < r → (r : WithTop ℝ) ≤ rUpper α w qh →
      c - pen ≤ competitiveRatio (discreteMech a (extendWeights p)) (worstCaseDistF α r w qh)) :
    c - pen ≤
      worstCaseRatio (discreteMech a (extendWeights p)) (alphaRegularDistSet α w (Set.Icc ql qh)) :=
  by
  have hql1 : ql < 1 := hqlh.trans_lt hqh1
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ ha0.le.trans (ha.monotone (Fin.zero_le _))
  have hΨ : discreteMech a (extendWeights p) ∈ mechSet :=
    discreteMech_mem_mechSet ha_nn (extendWeights_nonneg hp0 hp1) (extendWeights_sum_eq_one p)
  rw [worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨ hα0 hα1 hw hql0 hqlh hqh1,
    le_worstCaseRatio_iff hΨ (reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 hql1),
    reducedDistSetInterval_def]
  rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact (sub_le_self c hpen).trans (lpLower_le_competitiveRatio_of_le_last hα0 hα1 hw hql0 hqlh
      hqh1 ha ha0 ha0_le haw ha_up hp0 hp1 hL hR (Or.inl ⟨r, hr, rfl⟩))
  · rcases le_or_gt r (a (Fin.last (2 * N + 1))) with hrb | hbr
    · exact (sub_le_self c hpen).trans (lpLower_le_competitiveRatio_of_le_last hα0 hα1 hw hql0
        hqlh hqh1 ha ha0 ha0_le haw ha_up hp0 hp1 hL hR (Or.inr ⟨r, ⟨hr.1, hr.2, hrb⟩, rfl⟩))
    · exact hTail r hbr hr.2

/-- Repaired soundness theorem for `lpLowerVal` (`thm:LB_LP_robust` (i) repaired):
for any $N \in \mathbb{N}$ and strictly increasing grid $a : \mathrm{Fin}\ (2N + 2) \to \mathbb{R}$
with $0 < a_0 \le \underline{r}_\alpha(w, q_l)$, $a_{N + 1} = w$, and
$a_{2N+1} \le \overline{r}_\alpha(w, q_h)$ when $w < \overline{r}_\alpha(w, q_h)$,
$$\underline{\mathcal{L}}_{\alpha, q_l, q_h, \mathbb{A}} - \frac{1}{q_h (1 + (q_h^{-1} - 1)
(a_{2N+1} / w))} \mathbf{1}\{a_{2N+1} < \overline{r}_\alpha(w, q_h)\} \le
\mathcal{R}(\mathcal{P}, \mathcal{F}_\alpha(w, [q_l, q_h])).$$ -/
theorem lpLowerVal_sub_trunc_le_maximinRatio_Icc {N : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha0_le : a 0 ≤ rLower α w ql) (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) :
    lpLowerVal α w ql qh a -
        (if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh then
          1 / (qh * (1 + (qh⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w))) else 0) ≤
      maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  let b := a (Fin.last (2 * N + 1))
  let pen : ℝ :=
    if (b : WithTop ℝ) < rUpper α w qh then 1 / (qh * (1 + (qh⁻¹ - 1) * (b / w))) else 0
  have hwb : w ≤ b := by rw [← haw]; exact ha.monotone (Fin.mk_le_mk.2 (by omega))
  have hb0 : 0 < b := hw.trans_le hwb
  have hpen_nn : 0 ≤ pen := by
    dsimp [pen]; split_ifs
    · have : 0 ≤ (qh⁻¹ - 1) * (b / w) :=
        mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hqh0).2 hqh1.le)) (div_nonneg hb0.le hw.le)
      positivity
    · exact le_rfl
  rw [sub_le_iff_le_add, lpLowerVal_def]
  refine csSup_le ⟨0, 0, fun _ ↦ le_rfl, by simp,
    fun _ ↦ by rw [lpLowerLeftRhs_def]; simp, fun _ ↦ by rw [lpLowerRightRhs_def]; simp⟩ ?_
  rintro c ⟨p, hp0, hp1, hL, hR⟩
  rw [← sub_le_iff_le_add]
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ ha0.le.trans (ha.monotone (Fin.zero_le _))
  have hΨ : discreteMech a (extendWeights p) ∈ mechSet :=
    discreteMech_mem_mechSet ha_nn (extendWeights_nonneg hp0 hp1) (extendWeights_sum_eq_one p)
  have hne : (alphaRegularDistSet α w (Set.Icc ql qh)).Nonempty :=
    (reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 (hqlh.trans_lt hqh1)).mono
      (reducedDistSetInterval_subset_alphaRegularDistSet hα1 hw hql0 hqlh hqh1)
  refine le_trans ?_
    (worstCaseRatio_le_maximinRatio Subset.rfl hne (fun _ hμ ↦ alphaRegularDistSet_valid hμ) hΨ)
  refine lpLower_le_worstCaseRatio_of_right_tail hα0 hα1 hw hql0 hqlh hqh1 ha ha0 ha0_le haw ha_up
    hp0 hp1 hL hR hpen_nn fun r hbr hru ↦ ?_
  have hwr : w < r := hwb.trans_lt hbr
  have hpen_eq : pen = 1 / (qh * (1 + (qh⁻¹ - 1) * (b / w))) :=
    ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_lt_coe.2 hbr).trans_le hru) h
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (by linarith : c - pen ≤ 0).trans (competitiveRatio_nonneg hΨ _)
  · have hred_r : r ∈ reducedParamSet α w qh :=
      mem_reducedParamSet_iff.2 ⟨(rLower_lt_w hw hqh0 hqh1).le.trans hwr.le, Or.inr hru⟩
    have hmul_div := mul_survival_div_oracleOpt_ge_of_alphaRegular hα0 hα1 hw hqh0 hqh1 hwb
      (worstCaseDistF_mem_alphaRegularDistSet hα1 hw hqh0 hqh1 hred_r)
      (isOptimalReserve_worstCaseDistF hα0 hα1 hw hqh0 hqh1 hred_r) hbr
    have hsurv_b : survival (worstCaseDistF α r w qh) b = condSurvivalH α b 0 1 w qh :=
      survival_worstCaseDistF_of_ge_le hα1 hw hwr.le hqh0 hqh1.le hbr.le
    have horacle_r : oracleOpt (worstCaseDistF α r w qh) = r * condSurvivalH α r 0 1 w qh := by
      rw [oracleOpt_worstCaseDistF hα0 hα1 hw hqh0 hqh1 hred_r]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hwr.le (not_le.2 h)
    rw [hsurv_b, horacle_r] at hmul_div
    have hcr := competitiveRatio_discreteMech_worstCaseDistF_right_ge hα0 hα1 hw hqh0 hqh1 ha
      ha0 hp0 hp1 hwr.le hru (m := 2 * N) le_rfl
      ((ha.monotone (Fin.mk_le_mk.2 (by omega))).trans hbr.le)
    have hH_b_pos : 0 < b * condSurvivalH α b 0 1 w qh :=
      mul_pos hb0 (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
    have hH_r_pos : 0 < r * condSurvivalH α r 0 1 w qh :=
      mul_pos (hw.trans hwr) (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
    have hc_Hb : c * (b * condSurvivalH α b 0 1 w qh) ≤
        ∑ j : Fin (2 * N + 1),
          (if j.1 ≤ 2 * N then
            a j.castSucc * condSurvivalH α (a j.castSucc) 0 1 w qh * p j else 0) := by
      by_cases hn0 : N = 0
      · subst hn0
        have hbw : b = w := (congrArg a (Fin.ext rfl)).trans haw
        rw [hbw, condSurvivalH_right hw zero_lt_one hqh0]
        have hcL := (hL 0).trans_eq (lpLowerLeftRhs_last_eq α w ql hbw _)
        rw [Fin.sum_univ_one] at hcL
        have hcL' : c * w ≤ a 0 * p 0 :=
          (le_div_iff₀ hw).1 (hcL.trans_eq (by rw [one_div, div_eq_mul_inv, mul_comm]; rfl))
        have hsurv_ge := qh_le_condSurvivalH hα1 hw hqh0 hqh1.le (ha_nn 0)
          (by rw [← haw]; exact ha.monotone (Fin.mk_le_mk.2 (Nat.zero_le 1)))
        rw [Fin.sum_univ_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (0 : Fin 1).1 ≤ 2 * 0) h)]
        change c * (w * qh) ≤ a 0 * condSurvivalH α (a 0) 0 1 w qh * p 0
        linarith [mul_le_mul_of_nonneg_left hcL' hqh0.le,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsurv_ge (ha_nn 0)) (hp0 0)]
      · have hk_rhs := (hR ⟨N - 1, by omega⟩).trans_eq
          (lpLowerRightRhs_last_eq (Nat.pos_of_ne_zero hn0) α w qh a p)
        change c ≤ (1 / (b * condSurvivalH α b 0 1 w qh)) * _ at hk_rhs
        rwa [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hH_b_pos] at hk_rhs
    have hc1 : c ≤ 1 := (hL (Fin.last N)).trans (lpLowerLeftRhs_last_le_one hw
      (fun x y hxy ↦ ha (Fin.mk_lt_mk.2 hxy)) (by simpa [Fin.last] using haw)
      (fun j ↦ hp0 _) (sum_prefix_le_sum hp0 hp1))
    have hstep : c - pen ≤ (c * (b * condSurvivalH α b 0 1 w qh)) /
        (r * condSurvivalH α r 0 1 w qh) := by
      rw [← mul_div_assoc']
      calc c - pen ≤ (1 - pen) * c := by nlinarith
        _ ≤ _ := (mul_le_mul_of_nonneg_right (hpen_eq ▸ hmul_div) hc0.le).trans_eq (mul_comm _ _)
    exact (hstep.trans ((div_le_iff₀ hH_r_pos).2
      (hc_Hb.trans_eq (by rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hH_r_pos.ne'])))).trans hcr

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_inf'_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have hfs := ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.inf'_insert hs'] using (hf a (Finset.mem_insert_self a s)).min hfs

private lemma lpLowerValTail_attained {N : ℕ} {α w ql qh : ℝ} (hw : 0 < w)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (haw : a ⟨N + 1, by omega⟩ = w) :
    ∃ p : Fin (2 * N + 1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin (N + 1),
        lpLowerValTail α w ql qh a ≤ lpLowerLeftRhs α w ql
          (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩)
          (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i) ∧
      (∀ k : Fin N, lpLowerValTail α w ql qh a ≤ lpLowerRightRhs α w qh a p k) ∧
      ((a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh →
        lpLowerValTail α w ql qh a ≤ lpLowerTailRhs α w qh a p) := by
  let P : Set (Fin (2 * N + 1) → ℝ) := {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j ≤ 1}
  have hP_eq : P = (⋂ j : Fin (2 * N + 1), {p : Fin (2 * N + 1) → ℝ | 0 ≤ p j}) ∩
      {p : Fin (2 * N + 1) → ℝ | ∑ j, p j ≤ 1} := by
    ext p; simp [P]
  have hP_closed : IsClosed P := by
    rw [hP_eq]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (continuous_finset_sum_real Finset.univ (fun j (p : Fin (2 * N + 1) → ℝ) ↦ p j)
        fun j _ ↦ continuous_apply j) continuous_const)
  have hP_compact : IsCompact P := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hP_closed fun p hp j _ ↦ ⟨hp.1 j,
      (Finset.single_le_sum (fun m _ ↦ hp.1 m) (Finset.mem_univ j)).trans hp.2⟩
  let leftObj : (Fin (2 * N + 1) → ℝ) → ℝ := fun p ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N + 1) ↦ lpLowerLeftRhs α w ql
      (fun m : Fin (N + 2) ↦ a ⟨m.1, by omega⟩) (fun j : Fin (N + 1) ↦ p ⟨j.1, by omega⟩) i
  let rightObj : (Fin (2 * N + 1) → ℝ) → ℝ := fun p ↦ if hN : 0 < N then
    Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun k : Fin N ↦ lpLowerRightRhs α w qh a p k
    else 1
  let tailObj : (Fin (2 * N + 1) → ℝ) → ℝ := fun p ↦
    if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w qh then lpLowerTailRhs α w qh a p
    else 1
  let obj : (Fin (2 * N + 1) → ℝ) → ℝ := fun p ↦ min (leftObj p) (min (rightObj p) (tailObj p))
  have hcont_L : Continuous leftObj := continuous_finset_inf'_real _ _ _ fun i _ ↦
    continuous_const.mul <| continuous_finset_sum_real _ _ fun j _ ↦ by
      split_ifs <;> exact continuous_const.mul (continuous_apply _)
  have hcont_R : Continuous rightObj := by
    dsimp [rightObj]; split_ifs
    · exact continuous_finset_inf'_real _ _ _ fun k _ ↦ continuous_const.mul <|
        continuous_finset_sum_real _ _ fun j _ ↦ by
          split_ifs <;> [exact continuous_const.mul (continuous_apply _); exact continuous_const]
    · exact continuous_const
  have hcont_T : Continuous tailObj := by
    dsimp [tailObj]; split_ifs
    · exact continuous_const.mul <|
        continuous_finset_sum_real _ _ fun j _ ↦ continuous_const.mul (continuous_apply _)
    · exact continuous_const
  obtain ⟨p, hp_mem, hp_max⟩ := hP_compact.exists_isMaxOn ⟨0, fun _ ↦ le_rfl, by simp⟩
    (hcont_L.min (hcont_R.min hcont_T)).continuousOn
  have hval_le : lpLowerValTail α w ql qh a ≤ obj p := by
    rw [lpLowerValTail_def]
    refine csSup_le ⟨0, 0, fun _ ↦ le_rfl, by simp,
      fun _ ↦ by rw [lpLowerLeftRhs_def]; simp, fun _ ↦ by rw [lpLowerRightRhs_def]; simp,
      fun _ ↦ by rw [lpLowerTailRhs_def]; simp⟩ ?_
    rintro c ⟨q, hq0, hq1, hqL, hqR, hqT⟩
    have hc1 : c ≤ 1 := (hqL (Fin.last N)).trans (lpLowerLeftRhs_last_le_one hw
      (fun x y hxy ↦ ha (Fin.mk_lt_mk.2 hxy)) (by simpa [Fin.last] using haw)
      (fun j ↦ hq0 _) (sum_prefix_le_sum hq0 hq1))
    have hcR : c ≤ rightObj q := by
      dsimp [rightObj]; split_ifs with hN
      · exact Finset.le_inf' _ _ fun k _ ↦ hqR k
      · exact hc1
    have hcT : c ≤ tailObj q := by
      dsimp [tailObj]; split_ifs with hlt <;> [exact hqT hlt; exact hc1]
    exact (le_min (Finset.le_inf' _ _ fun i _ ↦ hqL i) (le_min hcR hcT)).trans (hp_max ⟨hq0, hq1⟩)
  refine ⟨p, hp_mem.1, hp_mem.2, fun i ↦ ?_, fun k ↦ ?_, fun hlt ↦ ?_⟩
  · exact hval_le.trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
  · have hle : obj p ≤ rightObj p := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [rightObj] at hle
    split_ifs at hle with hN
    · exact hval_le.trans (hle.trans (Finset.inf'_le _ (Finset.mem_univ k)))
    · exact absurd k.pos hN
  · have hle : obj p ≤ tailObj p := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [tailObj] at hle
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hle
    exact hval_le.trans hle

/-- Zero-penalty attaining discrete mechanism for `lpLowerValTail` (`thm:LB_LP_robust` (i)
with tail constraint restored). -/
theorem exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc {N : ℕ} {α w ql qh : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha0_le : a 0 ≤ rLower α w ql) (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) :
    ∃ Ψ ∈ mechSetOn a,
      lpLowerValTail α w ql qh a ≤
        worstCaseRatio Ψ (alphaRegularDistSet α w (Set.Icc ql qh)) := by
  have hqh0 : 0 < qh := hql0.trans_le hqlh
  have hwb : w ≤ a (Fin.last (2 * N + 1)) := by
    rw [← haw]; exact ha.monotone (Fin.mk_le_mk.2 (by omega))
  obtain ⟨p, hp0, hp1, hL, hR, hT⟩ := lpLowerValTail_attained hw ha haw
  refine ⟨discreteMech a (extendWeights p),
    discreteMech_mem_mechSetOn (extendWeights_nonneg hp0 hp1) (extendWeights_sum_eq_one p), ?_⟩
  simpa only [sub_zero] using lpLower_le_worstCaseRatio_of_right_tail hα0 hα1 hw hql0 hqlh hqh1
    ha ha0 ha0_le haw ha_up hp0 hp1 hL hR le_rfl (c := lpLowerValTail α w ql qh a) (pen := 0)
    fun r hbr hru ↦ by
      have hwr : w < r := hwb.trans_lt hbr
      have hcT := hT ((WithTop.coe_lt_coe.2 hbr).trans_le hru)
      rw [lpLowerTailRhs_def] at hcT
      have hH_pos : 0 < r * condSurvivalH α r 0 1 w qh :=
        mul_pos (hw.trans hwr) (condSurvivalH_pos hα1 hw zero_lt_one hqh0 hqh1.le)
      have hH_le : r * condSurvivalH α r 0 1 w qh ≤ rUpperRevBound α w qh :=
        mul_condSurvivalH_zero_one_le_rUpperRevBound hα0 hα1 hw hqh0 hqh1 (hw.trans hwr).le hru
      have hcr := competitiveRatio_discreteMech_worstCaseDistF_right_ge hα0 hα1 hw hqh0 hqh1 ha
        ha0 hp0 hp1 hwr.le hru (m := 2 * N) le_rfl
        ((ha.monotone (Fin.mk_le_mk.2 (by omega))).trans hbr.le)
      rw [Finset.sum_congr rfl fun j _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt_succ j.isLt) h] at hcr
      rw [sub_zero]; refine hcT.trans (le_trans ?_ hcr)
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hH_pos hH_le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (ha0.le.trans (ha.monotone
          (Fin.zero_le _))) (condSurvivalH_nonneg hα1 hw zero_lt_one hqh1.le)) (hp0 j))

/-- Zero-penalty soundness theorem for `lpLowerValTail` (`thm:LB_LP_robust` (i) with tail
constraint restored). -/
theorem lpLowerValTail_le_maximinRatio_Icc {N : ℕ} {α w ql qh : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hql0 : 0 < ql) (hqlh : ql ≤ qh) (hqh1 : qh < 1) {a : Fin (2 * N + 2) → ℝ}
    (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w ql)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w qh →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w qh) :
    lpLowerValTail α w ql qh a ≤
      maximinRatio mechSet (alphaRegularDistSet α w (Set.Icc ql qh)) := by
  obtain ⟨Ψ, hΨ_on, hΨ_le⟩ := exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc hα0 hα1 hw
    hql0 hqlh hqh1 ha ha0 ha0_le haw ha_up
  rcases (mem_mechSetOn_iff a).1 hΨ_on with ⟨q, hq0, hq1, rfl⟩
  have hΨ : discreteMech a q ∈ mechSet :=
    discreteMech_mem_mechSet (fun j ↦ ha0.le.trans (ha.monotone (Fin.zero_le j))) hq0 hq1
  have hne : (alphaRegularDistSet α w (Set.Icc ql qh)).Nonempty :=
    (reducedDistSetInterval_nonempty (α := α) (qh := qh) hw hql0 (hqlh.trans_lt hqh1)).mono
      (reducedDistSetInterval_subset_alphaRegularDistSet hα1 hw hql0 hqlh hqh1)
  exact hΨ_le.trans
    (worstCaseRatio_le_maximinRatio Subset.rfl hne (fun _ hμ ↦ alphaRegularDistSet_valid hμ) hΨ)

/-- Singleton-$q$ specialization of `lpLowerVal_sub_trunc_le_maximinRatio_Icc` (`thm:LB_LP` (i)
repaired). -/
theorem lpLowerVal_sub_trunc_le_maximinRatio_singleton {N : ℕ} {α w q : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {a : Fin (2 * N + 2) → ℝ}
    (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w q)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w q →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) :
    lpLowerVal α w q q a -
        (if (a (Fin.last (2 * N + 1)) : WithTop ℝ) < rUpper α w q then
          1 / (q * (1 + (q⁻¹ - 1) * (a (Fin.last (2 * N + 1)) / w))) else 0) ≤
      maximinRatio mechSet (alphaRegularDistSet α w {q}) := by
  simpa [Set.Icc_self] using
    lpLowerVal_sub_trunc_le_maximinRatio_Icc hα0 hα1 hw hq0 le_rfl hq1 ha ha0 ha0_le haw ha_up

/-- Singleton-$q$ specialization of `exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc`
(`thm:LB_LP` (i) with tail constraint restored). -/
theorem exists_discreteMech_lpLowerValTail_le_worstCaseRatio_singleton {N : ℕ} {α w q : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    {a : Fin (2 * N + 2) → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (ha0_le : a 0 ≤ rLower α w q) (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w q →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) :
    ∃ Ψ ∈ mechSetOn a,
      lpLowerValTail α w q q a ≤ worstCaseRatio Ψ (alphaRegularDistSet α w {q}) := by
  simpa [Set.Icc_self] using exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc hα0 hα1 hw
    hq0 le_rfl hq1 ha ha0 ha0_le haw ha_up

/-- Singleton-$q$ specialization of `lpLowerValTail_le_maximinRatio_Icc` (`thm:LB_LP` (i) with
tail constraint restored). -/
theorem lpLowerValTail_le_maximinRatio_singleton {N : ℕ} {α w q : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {a : Fin (2 * N + 2) → ℝ}
    (ha : StrictMono a) (ha0 : 0 < a 0) (ha0_le : a 0 ≤ rLower α w q)
    (haw : a ⟨N + 1, by omega⟩ = w)
    (ha_up : (w : WithTop ℝ) < rUpper α w q →
      (a (Fin.last (2 * N + 1)) : WithTop ℝ) ≤ rUpper α w q) :
    lpLowerValTail α w q q a ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) := by
  simpa [Set.Icc_self] using
    lpLowerValTail_le_maximinRatio_Icc hα0 hα1 hw hq0 le_rfl hq1 ha ha0 ha0_le haw ha_up

end Papers.arxiv_2103_05611
