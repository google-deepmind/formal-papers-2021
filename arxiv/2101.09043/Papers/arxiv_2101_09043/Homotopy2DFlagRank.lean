module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09043.Homotopy2DFlags

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09043.FlagCounterexample

/-!
# Flag Connected Components, Column Supports, and Union Row Full Rank in 2D

This module formalizes Section 3.2.1 (Lemma 3.12(ii)–(v) and Lemma 3.14) of Xuping Zhang and
Haimei Huo, *Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue Problems*
(`arXiv:2101.09043v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.09043».flagOfInterval`: unified flag `F_γ` associated to a first-column
  zero-valued interval `γ = {(0, j) | t₀ ≤ j < t₀ + s}`.
* `Papers.«arxiv-2101.09043».isZeroConnectedComponent_flagBottomCorner`,
  `Papers.«arxiv-2101.09043».isZeroConnectedComponent_flagTopCorner`,
  `Papers.«arxiv-2101.09043».isZeroConnectedComponent_flagInteriorEven`,
  `Papers.«arxiv-2101.09043».isZeroConnectedSet_flagInteriorOdd`: Lemma 3.12(ii)–(iv).
* `Papers.«arxiv-2101.09043».colSupportOfRows_flagBottomCorner_eq`,
  `Papers.«arxiv-2101.09043».colSupportOfRows_flagTopCorner_eq`,
  `Papers.«arxiv-2101.09043».colSupportOfRows_flagInteriorEven_eq`,
  `Papers.«arxiv-2101.09043».colSupportOfRows_flagInteriorOdd_eq`,
  `Papers.«arxiv-2101.09043».colSupportOfRows_flagInteriorOdd_eq_of_five_le`,
  `Papers.«arxiv-2101.09043».IsStencilOp.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset`,
  `Papers.«arxiv-2101.09043».exists_counterexample_colSupportOfRows_flagInteriorOdd_three`,
  `Papers.«arxiv-2101.09043».not_forall_colSupportOfRows_flagInteriorOdd_eq`: Lemma 3.12(v)
  sharp equality, general stencil column-support containment
  (`IsStencilOp.colSupportOfRows_flagOfInterval_subset`), and the `s = 3` counterexample.
* `Papers.«arxiv-2101.09043».linearIndependent_rows_flag_union`,
  `Papers.«arxiv-2101.09043».linearIndependent_rows_flagOfInterval_union`: Lemma 3.14.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Lemma 3.12(ii)–(v) (`nonlinear_eigenvalue_problem.tex:816-826`): `flagOfInterval`,
    `isZeroConnectedComponent_flagBottomCorner`, `isZeroConnectedComponent_flagTopCorner`,
    `isZeroConnectedComponent_flagInteriorEven`, `isZeroConnectedSet_flagInteriorOdd`,
    `colSupportOfRows_flagBottomCorner_eq`, `colSupportOfRows_flagTopCorner_eq`,
    `colSupportOfRows_flagInteriorEven_eq`,
    `IsStencilOp.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset`,
    `colSupportOfRows_flagInteriorOdd_eq`, `colSupportOfRows_flagInteriorOdd_eq_of_five_le`,
    `IsStencilOp.colSupportOfRows_flagInteriorOdd_three_eq_diff_of_diag_zero`,
    `exists_counterexample_colSupportOfRows_flagInteriorOdd_three`,
    `not_forall_colSupportOfRows_flagInteriorOdd_eq`
  * Lemma 3.14 (`nonlinear_eigenvalue_problem.tex:991-1000`):
    `IsStencilOp.linearIndependent_rows_flag_union`, `linearIndependent_rows_flag_union`,
    `IsStencilOp.linearIndependent_rows_flagOfInterval_union`,
    `linearIndependent_rows_flagOfInterval_union`

## Formalization notes

* In Lemma 3.12(v) (`nonlinear_eigenvalue_problem.tex:824`, `arXiv:2101.09043v1`), the statement
  asserts `C_G = Γ(G)` across all cases (2), (3), and (4) whenever `s ≥ 3`. For Case (4)
  (`flagInteriorOdd t₀ s`) at `s = 3`, `R_G` is the singleton `{(0, t₀ + 1)}`, so whenever
  `M((0, t₀ + 1), (0, t₀ + 1)) = 0` one obtains `C_G = G \ {(0, t₀ + 1)} ≠ G` even for
  parameters `K ∉ U₁` (`K ∉ multipleEigenvalueSet2D`) with strictly negative off-diagonal entries
  (`exists_counterexample_colSupportOfRows_flagInteriorOdd_three`,
  `not_forall_colSupportOfRows_flagInteriorOdd_eq`). Exact equality `C_G = G` holds for all odd
  `s ≥ 5` and at `s = 3` whenever `M((0, t₀ + 1), (0, t₀ + 1)) ≠ 0`
  (`colSupportOfRows_flagInteriorOdd_eq`, `colSupportOfRows_flagInteriorOdd_eq_of_five_le`), while
  `C_G ⊆ G` holds unconditionally for all `s ≥ 2`
  (`IsStencilOp.colSupportOfRows_flagOfInterval_subset`), which suffices for Lemma 3.14 and
  Theorem 3.15.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2101_09043

/-! ### 1. Flag Bands and Zero-Propagation Helpers -/

private def flagBand {m n : ℕ} (kMax : ℕ) (lo hi : ℕ → ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.1 < kMax ∧ lo p.1.1 ≤ p.2.1 ∧ p.2.1 < hi p.1.1}

private lemma zeroConnected_chain {m n : ℕ} {φ : Fin m × Fin n → ℝ} (f : ℕ → Fin m × Fin n)
    (a b : ℕ) (hab : a ≤ b) (hzero : ∀ k, a ≤ k → k ≤ b → φ (f k) = 0)
    (hadj : ∀ k, a ≤ k → k < b → GridAdj (f k) (f (k + 1))) :
    ZeroConnected φ (f a) (f b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact zeroConnected_refl (hzero 0 le_rfl le_rfl)
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact zeroConnected_refl (hzero (b + 1) le_rfl le_rfl)
    · exact zeroConnected_trans
        (ih (by omega) (fun k hka hkb ↦ hzero k hka (by omega))
          (fun k hka hkb ↦ hadj k hka (by omega)))
        (zeroConnected_of_adj (hzero b (by omega) (by omega)) (hzero (b + 1) (by omega) le_rfl)
          (hadj b (by omega) (by omega)))

private lemma zeroConnected_col_segment {m n : ℕ} {φ : Fin m × Fin n → ℝ}
    (i : Fin m) (a b : ℕ) (hb : b < n) (hab : a ≤ b)
    (hzero : ∀ (j : ℕ) (hj : j < n), a ≤ j → j ≤ b → φ (i, ⟨j, hj⟩) = 0) :
    ZeroConnected φ (i, ⟨a, by omega⟩) (i, ⟨b, hb⟩) := by
  have hch := zeroConnected_chain (fun j ↦ (i, (⟨min j b, by omega⟩ : Fin n))) a b hab
    (fun k hka hkb ↦ by simpa [Nat.min_eq_left hkb] using hzero k (by omega) hka hkb)
    (fun k _ hkb ↦ (gridAdj_iff_cases _ _).mpr (Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩))
  convert hch using 2 <;> ext
  · exact (Nat.min_eq_left hab).symm
  · exact (Nat.min_eq_right le_rfl).symm

private lemma zeroConnected_row_segment {m n : ℕ} {φ : Fin m × Fin n → ℝ}
    (j : Fin n) (a b : ℕ) (hb : b < m) (hab : a ≤ b)
    (hzero : ∀ (i : ℕ) (hi : i < m), a ≤ i → i ≤ b → φ (⟨i, hi⟩, j) = 0) :
    ZeroConnected φ (⟨a, by omega⟩, j) (⟨b, hb⟩, j) := by
  have hch := zeroConnected_chain (fun i ↦ ((⟨min i b, by omega⟩ : Fin m), j)) a b hab
    (fun k hka hkb ↦ by simpa [Nat.min_eq_left hkb] using hzero k (by omega) hka hkb)
    (fun k _ hkb ↦ (gridAdj_iff_cases _ _).mpr (Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩))
  convert hch using 2 <;> ext
  · exact (Nat.min_eq_left hab).symm
  · exact (Nat.min_eq_right le_rfl).symm

private lemma isZeroConnectedSet_flagBand {m n : ℕ} (hm : 0 < m) {φ : Fin m × Fin n → ℝ}
    (kMax : ℕ) (lo hi : ℕ → ℕ)
    (hmono_lo : ∀ i, i + 1 < kMax → lo i ≤ lo (i + 1))
    (hmono_hi : ∀ i, i + 1 < kMax → hi (i + 1) ≤ hi i)
    (hzero : ∀ p ∈ flagBand kMax lo hi, φ p = 0) :
    IsZeroConnectedSet φ (flagBand kMax lo hi) := by
  have hlo_le : ∀ a b, a ≤ b → b < kMax → lo a ≤ lo b := fun a b hab hbk ↦ by
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases lt_or_eq_of_le hab with ha | rfl
      · exact (ih (by omega) (by omega)).trans (hmono_lo b hbk)
      · exact le_rfl
  have hhi_le : ∀ a b, a ≤ b → b < kMax → hi b ≤ hi a := fun a b hab hbk ↦ by
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases lt_or_eq_of_le hab with ha | rfl
      · exact (hmono_hi b hbk).trans (ih (by omega) (by omega))
      · exact le_rfl
  refine ⟨hzero, fun p hp q hq ↦ ?_⟩
  have hlo0_n : lo 0 < n := by
    have := hlo_le 0 p.1.1 (Nat.zero_le _) hp.1; have := hhi_le 0 p.1.1 (Nat.zero_le _) hp.1
    have := p.2.2; rcases hp with ⟨_, hp2l, hp2u⟩; omega
  have hto0 : ∀ r ∈ flagBand kMax lo hi, ZeroConnected φ (⟨0, hm⟩, ⟨lo 0, hlo0_n⟩) r := by
    rintro ⟨i, j⟩ ⟨hik, hlo, hhi⟩; dsimp only at hik hlo hhi
    have hhi_i : hi i.1 ≤ hi 0 := hhi_le 0 i.1 (Nat.zero_le _) hik
    have hlo0_i : lo 0 ≤ lo i.1 := hlo_le 0 i.1 (Nat.zero_le _) hik
    have h1 := zeroConnected_col_segment ⟨0, hm⟩ (lo 0) (lo i.1) (by omega) hlo0_i
      (fun r hr _ _ ↦ hzero (⟨0, hm⟩, ⟨r, hr⟩)
        ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
    have h2 := zeroConnected_row_segment ⟨lo i.1, by omega⟩ 0 i.1 i.2 (Nat.zero_le _)
      (fun c hc _ hcb ↦ hzero (⟨c, hc⟩, ⟨lo i.1, by omega⟩)
        ⟨by dsimp; omega, by dsimp; exact hlo_le c i.1 hcb hik,
         by dsimp; have := hhi_le c i.1 hcb hik; omega⟩)
    have h3 := zeroConnected_col_segment i (lo i.1) j.1 j.2 hlo
      (fun r hr _ _ ↦ hzero (i, ⟨r, hr⟩) ⟨by dsimp; exact hik, by dsimp; omega, by dsimp; omega⟩)
    exact zeroConnected_trans (zeroConnected_trans h1 h2) h3
  exact zeroConnected_trans (zeroConnected_symm (hto0 p hp)) (hto0 q hq)

private lemma isZeroConnectedComponent_flagBand {m n : ℕ} (hm : 0 < m) {φ : Fin m × Fin n → ℝ}
    (kMax : ℕ) (lo hi : ℕ → ℕ) (hk0 : 0 < kMax) (hkm : kMax < m)
    (h0_gap : lo 0 < hi 0) (hhi_le : ∀ i < kMax, hi i ≤ n)
    (hconn : IsZeroConnectedSet φ (flagBand kMax lo hi))
    (hlo_bnd : (∀ i < kMax, lo i = 0) ∨
      (0 < lo 0 ∧ (∀ i, i + 1 < kMax → lo (i + 1) = lo i + 1) ∧
        ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : lo i - 1 < n),
          φ (⟨i, hi_m⟩, ⟨lo i - 1, hj⟩) ≠ 0))
    (hhi_bnd : (∀ i < kMax, hi i = n) ∨
      (hi 0 < n ∧ (∀ i, i + 1 < kMax → hi (i + 1) + 1 = hi i) ∧
        ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : hi i < n),
          φ (⟨i, hi_m⟩, ⟨hi i, hj⟩) ≠ 0))
    (htip_bnd : ∀ (j : ℕ) (hj : j < n), lo (kMax - 1) ≤ j → j < hi (kMax - 1) →
      φ (⟨kMax, hkm⟩, ⟨j, hj⟩) ≠ 0) :
    IsZeroConnectedComponent φ (flagBand kMax lo hi) := by
  have hhi0 := hhi_le 0 hk0
  refine isZeroConnectedComponent_of_boundary hconn
    ⟨(⟨0, hm⟩, ⟨lo 0, by omega⟩), ⟨hk0, le_rfl, h0_gap⟩⟩ fun p hp q hadj hq ↦ ?_
  rcases hp with ⟨hp1, hp2l, hp2u⟩
  simp only [flagBand, Set.mem_ofPred_eq, not_and, not_lt] at hq
  have hfail_hi : q.1.1 < kMax → lo q.1.1 ≤ q.2.1 → q.2.1 ≤ hi q.1.1 → φ q ≠ 0 := by
    intro hqs hqlo hqle
    rcases hhi_bnd with htop | ⟨_, _, hdiag_hi⟩
    · have h1 := hq hqs hqlo; rw [htop _ hqs] at h1; exact absurd q.2.2 (not_lt.mpr h1)
    · have hhii_n := hhi_le q.1.1 hqs
      have hq' : q = (⟨q.1.1, q.1.2⟩, ⟨hi q.1.1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by dsimp; have := hq hqs hqlo; omega))
      rw [hq']; exact hdiag_hi q.1.1 q.1.2 hqs (by omega)
  have hfail_lo : q.1.1 < kMax → q.2.1 < lo q.1.1 → lo q.1.1 ≤ q.2.1 + 1 → φ q ≠ 0 := by
    intro hqs hqlo hqge
    rcases hlo_bnd with hbot | ⟨_, _, hdiag_lo⟩
    · rw [hbot _ hqs] at hqlo; omega
    · have hq' : q = (⟨q.1.1, q.1.2⟩, ⟨lo q.1.1 - 1, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by dsimp; omega))
      rw [hq']; exact hdiag_lo q.1.1 q.1.2 hqs (by omega)
  rcases (gridAdj_iff_cases p q).mp hadj with ⟨hq2, hR | hL⟩ | ⟨hq1, hU | hD⟩
  · have hq2' : q.2.1 = p.2.1 := congrArg Fin.val hq2.symm
    by_cases hqs : q.1.1 < kMax
    · by_cases hqlo : lo q.1.1 ≤ q.2.1
      · refine hfail_hi hqs hqlo ?_
        rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop _ hqs]; exact Nat.le_of_lt q.2.2
        · have := hstep_hi p.1.1 (by omega); rw [← hR]; omega
      · refine hfail_lo hqs (Nat.lt_of_not_le hqlo) ?_
        rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · rw [hbot _ hqs]; exact Nat.zero_le _
        · have := hstep_lo p.1.1 (by omega); rw [← hR]; omega
    · have hq' : q = (⟨kMax, hkm⟩, ⟨q.2.1, q.2.2⟩) := Prod.ext (Fin.ext (by dsimp; omega)) rfl
      have hp1_eq : p.1.1 = kMax - 1 := by omega
      rw [hq']; exact htip_bnd q.2.1 q.2.2 (hp1_eq ▸ (hq2' ▸ hp2l)) (hp1_eq ▸ (hq2' ▸ hp2u))
  · have := congrArg Fin.val hq2; have hq1' : q.1.1 = p.1.1 - 1 := by omega
    have hlo_prev : lo q.1.1 ≤ lo p.1.1 := by
      rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · rw [hbot _ (by omega), hbot _ hp1]
      · have h1 : q.1.1 + 1 = p.1.1 := by omega
        have h := hstep_lo q.1.1 (by omega); rw [h1] at h; omega
    have hhi_prev : hi p.1.1 ≤ hi q.1.1 := by
      rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop _ hp1, htop _ (by omega)]
      · have h1 : q.1.1 + 1 = p.1.1 := by omega
        have h := hstep_hi q.1.1 (by omega); rw [h1] at h; omega
    have hq' := hq; rw [hq1'] at hq' hlo_prev hhi_prev
    exact absurd (hq' (by omega) (by omega)) (by omega)
  · have hq1' : q.1.1 = p.1.1 := congrArg Fin.val hq1.symm
    have hloq : lo q.1.1 = lo p.1.1 := congrArg lo hq1'
    have hhiq : hi q.1.1 = hi p.1.1 := congrArg hi hq1'
    exact hfail_hi (by omega) (by omega) (by omega)
  · have hq1' : q.1.1 = p.1.1 := congrArg Fin.val hq1.symm
    have hloq : lo q.1.1 = lo p.1.1 := congrArg lo hq1'
    have hhiq : hi q.1.1 = hi p.1.1 := congrArg hi hq1'
    have hq' := hq; rw [hq1'] at hq'; exact hfail_lo (by omega) (by omega) (by omega)

private lemma flagBand_zeroRows_and_colSupport {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (kMax : ℕ) (lo hi : ℕ → ℕ) (hk0 : 0 < kMax)
    (hhi_le : ∀ i < kMax, hi i ≤ n) (hzero : ∀ p ∈ flagBand kMax lo hi, φ p = 0)
    (hlo_bnd : (∀ i < kMax, lo i = 0) ∨
      (0 < lo 0 ∧ (∀ i, i + 1 < kMax → lo (i + 1) = lo i + 1) ∧
        ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : lo i - 1 < n),
          φ (⟨i, hi_m⟩, ⟨lo i - 1, hj⟩) ≠ 0))
    (hhi_bnd : (∀ i < kMax, hi i = n) ∨
      (hi 0 < n ∧ (∀ i, i + 1 < kMax → hi (i + 1) + 1 = hi i) ∧
        ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : hi i < n),
          φ (⟨i, hi_m⟩, ⟨hi i, hj⟩) ≠ 0))
    (hnot_both : ¬ ((∀ i < kMax, lo i = 0) ∧ (∀ i < kMax, hi i = n)))
    (htip_gap : hi (kMax - 1) ≤ lo (kMax - 1) + 1 ∨
      (0 < lo 0 ∧ hi 0 < n ∧ hi (kMax - 1) ≤ lo (kMax - 1) + 2)) :
    (∀ p : Fin m × Fin n, p ∈ zeroRowsOfSet φ (flagBand kMax lo hi) ↔
      p.1.1 + 1 < kMax ∧ lo (p.1.1 + 1) ≤ p.2.1 ∧ p.2.1 < hi (p.1.1 + 1)) ∧
    colSupportOfRows M (zeroRowsOfSet φ (flagBand kMax lo hi)) ⊆ flagBand kMax lo hi ∧
    ((2 ≤ kMax ∧ lo 1 < hi 1 ∧ (lo 1 + 2 ≤ hi 1 ∨
        ∀ p ∈ zeroRowsOfSet φ (flagBand kMax lo hi), M p p ≠ 0)) →
      colSupportOfRows M (zeroRowsOfSet φ (flagBand kMax lo hi)) = flagBand kMax lo hi) := by
  have _ := hk0
  have hlo_step : ∀ i, i + 1 < kMax → lo i ≤ lo (i + 1) := fun i hik ↦ by
    rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · rw [hbot _ (by omega), hbot _ hik]
    · have := hstep_lo i hik; omega
  have hhi_step : ∀ i, i + 1 < kMax → hi (i + 1) ≤ hi i := fun i hik ↦ by
    rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop _ hik, htop _ (by omega)]
    · have := hstep_hi i hik; omega
  have hrow_iff : ∀ p : Fin m × Fin n, p ∈ zeroRowsOfSet φ (flagBand kMax lo hi) ↔
      p.1.1 + 1 < kMax ∧ lo (p.1.1 + 1) ≤ p.2.1 ∧ p.2.1 < hi (p.1.1 + 1) := by
    intro p; rw [mem_zeroRowsOfSet_iff]; constructor
    · rintro ⟨⟨hp1, hp2l, hp2u⟩, _, hup, hdn⟩
      have hu : (∀ i < kMax, hi i = n) ∨ p.2.1 + 1 < hi p.1.1 := by
        rcases hhi_bnd with htop | ⟨hhi0_n, _, hdiag_hi⟩
        · exact Or.inl htop
        · right; by_contra hge
          have hhi_le0 : ∀ k < kMax, hi k ≤ hi 0 := by
            intro k; induction k with
            | zero => intro _; exact le_rfl
            | succ k ihk => intro hkk; have := ihk (by omega); have := hhi_step k hkk; omega
          have hhii_n := hhi_le0 p.1.1 hp1; have hup0 := hup (by omega)
          have hpt : (p.1, (⟨p.2.1 + 1, by omega⟩ : Fin n)) =
              (⟨p.1.1, p.1.2⟩, ⟨hi p.1.1, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [hpt] at hup0; exact hdiag_hi p.1.1 p.1.2 hp1 (by omega) hup0
      have hd : (∀ i < kMax, lo i = 0) ∨ lo p.1.1 < p.2.1 := by
        rcases hlo_bnd with hbot | ⟨hlo0, hstep_lo, hdiag_lo⟩
        · exact Or.inl hbot
        · right; by_contra hle
          have hlo_ge0 : ∀ k < kMax, lo 0 ≤ lo k := by
            intro k; induction k with
            | zero => intro _; exact le_rfl
            | succ k ihk => intro hkk; have := ihk (by omega); have := hstep_lo k hkk; omega
          have hloi : 0 < lo p.1.1 := by have := hlo_ge0 p.1.1 hp1; omega
          have hdn0 := hdn (by omega)
          have hpt : (p.1, (⟨p.2.1 - 1, by omega⟩ : Fin n)) =
              (⟨p.1.1, p.1.2⟩, ⟨lo p.1.1 - 1, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [hpt] at hdn0; exact hdiag_lo p.1.1 p.1.2 hp1 (by omega) hdn0
      have hp1_lt : p.1.1 + 1 < kMax := by
        by_contra hge; have hp1_eq : p.1.1 = kMax - 1 := by omega
        rw [hp1_eq] at hp2l hp2u hu hd
        rcases hu with htop | hup' <;> rcases hd with hbot | hdn'
        · exact hnot_both ⟨hbot, htop⟩
        · have := htop (kMax - 1) (by omega)
          rcases htip_gap with h1 | ⟨_, h0n, _⟩; · omega
          · have := htop 0 (by omega); omega
        · have := hbot (kMax - 1) (by omega)
          rcases htip_gap with h1 | ⟨h00, _, _⟩; · omega
          · have := hbot 0 (by omega); omega
        · rcases htip_gap with h1 | ⟨_, _, h2⟩ <;> omega
      refine ⟨hp1_lt, ?_, ?_⟩
      · rcases hd with hbot | _
        · rw [hbot _ hp1_lt]; exact Nat.zero_le _
        · rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩
          · rw [hbot _ hp1_lt]; exact Nat.zero_le _
          · have := hstep_lo p.1.1 hp1_lt; omega
      · rcases hu with htop | _
        · rw [htop _ hp1_lt]; exact p.2.2
        · rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩
          · rw [htop _ hp1_lt]; exact p.2.2
          · have := hstep_hi p.1.1 hp1_lt; omega
    · rintro ⟨hp1, hp2l, hp2u⟩
      have := hlo_step p.1.1 hp1; have := hhi_step p.1.1 hp1
      have hup_mem : ∀ hj : p.2.1 + 1 < n,
          (p.1, (⟨p.2.1 + 1, hj⟩ : Fin n)) ∈ flagBand kMax lo hi := by
        intro hj; dsimp only [flagBand, Set.mem_ofPred_eq]; refine ⟨by omega, by omega, ?_⟩
        rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop _ (by omega)]; exact hj
        · have := hstep_hi p.1.1 hp1; omega
      have hdn_mem : ∀ hj : 0 < p.2.1,
          (p.1, (⟨p.2.1 - 1, by omega⟩ : Fin n)) ∈ flagBand kMax lo hi := by
        intro hj; dsimp only [flagBand, Set.mem_ofPred_eq]; refine ⟨by omega, ?_, by omega⟩
        rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · rw [hbot _ (by omega)]; exact Nat.zero_le _
        · have := hstep_lo p.1.1 hp1; omega
      refine ⟨⟨by omega, by omega, by omega⟩, hzero p ⟨by omega, by omega, by omega⟩,
        fun hj ↦ hzero _ (hup_mem hj), fun hj ↦ hzero _ (hdn_mem hj)⟩
  have hsub : colSupportOfRows M (zeroRowsOfSet φ (flagBand kMax lo hi)) ⊆
      flagBand kMax lo hi := by
    rintro q ⟨p, hp, hMne⟩
    obtain ⟨hp1, hp2l, hp2u⟩ := (hrow_iff p).mp hp
    have := hlo_step p.1.1 hp1; have := hhi_step p.1.1 hp1
    by_cases hpq : p = q
    · subst hpq; exact ⟨by omega, by omega, by omega⟩
    · have hadj : GridAdj p q := by_contra fun hnadj ↦ hMne (hM.not_adj_zero p q hpq hnadj)
      rcases (gridAdj_iff_cases p q).mp hadj with ⟨hq2, hR | hL⟩ | ⟨hq1, hU | hD⟩
      · have hq2' : p.2.1 = q.2.1 := congrArg Fin.val hq2; have hq1' : q.1.1 = p.1.1 + 1 := hR.symm
        dsimp only [flagBand, Set.mem_ofPred_eq]; rw [hq1']; exact ⟨by omega, by omega, by omega⟩
      · have hq2' : p.2.1 = q.2.1 := congrArg Fin.val hq2
        have hlo_prev : lo (p.1.1 - 1) ≤ lo p.1.1 := by
          have h := hlo_step (p.1.1 - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
        have hhi_prev : hi p.1.1 ≤ hi (p.1.1 - 1) := by
          have h := hhi_step (p.1.1 - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
        have hq_prev : q.1.1 = p.1.1 - 1 := by omega
        dsimp only [flagBand, Set.mem_ofPred_eq]; rw [hq_prev]; exact ⟨by omega, by omega, by omega⟩
      · dsimp only [flagBand, Set.mem_ofPred_eq]; rw [hq1] at hp1 hp2l hp2u
        have := hlo_step q.1.1 hp1; have := hhi_step q.1.1 hp1; have := q.2.2
        have hq2_hi : q.2.1 < hi q.1.1 := by
          rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop _ (by omega)]; exact q.2.2
          · have := hstep_hi q.1.1 hp1; omega
        exact ⟨by omega, by omega, hq2_hi⟩
      · dsimp only [flagBand, Set.mem_ofPred_eq]; rw [hq1] at hp1 hp2l hp2u
        have := hlo_step q.1.1 hp1; have := hhi_step q.1.1 hp1
        have hq2_lo : lo q.1.1 ≤ q.2.1 := by
          rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · rw [hbot _ (by omega)]; exact Nat.zero_le _
          · have := hstep_lo q.1.1 hp1; omega
        exact ⟨by omega, hq2_lo, by omega⟩
  refine ⟨hrow_iff, hsub, fun ⟨hk2, hgap1, hcol1_or⟩ ↦ Subset.antisymm hsub ?_⟩
  rintro q ⟨hq1, hq2l, hq2u⟩
  by_cases hq1_zero : q.1.1 = 0
  · have hhi1_n := hhi_le 1 (by omega)
    have hlo0 : lo q.1.1 = lo 0 := congrArg lo hq1_zero
    have hhi0 : hi q.1.1 = hi 0 := congrArg hi hq1_zero
    have hlo1_ge : lo 0 ≤ lo 1 := by simpa using hlo_step 0 (by omega)
    have hhi1_le : hi 1 ≤ hi 0 := by simpa using hhi_step 0 (by omega)
    by_cases hq2_lo : q.2.1 < lo 1
    · have hlo1_eq : lo 1 = q.2.1 + 1 := by
        rcases hlo_bnd with hbot | ⟨_, hstep_lo, _⟩; · have := hbot 1 (by omega); omega
        · have := hstep_lo 0 (by omega); simp only [zero_add] at this; omega
      have hq2_add : q.2.1 + 1 < n := by omega
      refine ⟨(q.1, ⟨q.2.1 + 1, hq2_add⟩), (hrow_iff _).mpr
        (by dsimp; simp only [hq1_zero, zero_add]; exact ⟨by omega, by omega, by omega⟩), ?_⟩
      exact (hM.adj_neg (q.1, ⟨q.2.1 + 1, hq2_add⟩) q
        ((gridAdj_iff_cases (q.1, ⟨q.2.1 + 1, hq2_add⟩) q).mpr (Or.inr ⟨rfl, Or.inr rfl⟩))).ne
    · have hq2_ge : lo 1 ≤ q.2.1 := Nat.le_of_not_lt hq2_lo
      by_cases hq2_gt : lo 1 < q.2.1
      · have hq2_sub : q.2.1 - 1 < n := by omega
        have hq2_sub_hi : q.2.1 - 1 < hi 1 := by
          rcases hhi_bnd with htop | ⟨_, hstep_hi, _⟩; · rw [htop 1 (by omega)]; omega
          · have := hstep_hi 0 (by omega); simp only [zero_add] at this; omega
        refine ⟨(q.1, ⟨q.2.1 - 1, hq2_sub⟩), (hrow_iff _).mpr
          (by dsimp; simp only [hq1_zero, zero_add]; exact ⟨by omega, by omega, hq2_sub_hi⟩), ?_⟩
        exact (hM.adj_neg (q.1, ⟨q.2.1 - 1, hq2_sub⟩) q
          ((gridAdj_iff_cases (q.1, ⟨q.2.1 - 1, hq2_sub⟩) q).mpr
            (Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩))).ne
      · have hq2_eq : q.2.1 = lo 1 := by omega
        by_cases hq2_up : q.2.1 + 1 < hi 1
        · have hq2_add : q.2.1 + 1 < n := by omega
          refine ⟨(q.1, ⟨q.2.1 + 1, hq2_add⟩), (hrow_iff _).mpr
            (by dsimp; simp only [hq1_zero, zero_add]; exact ⟨by omega, by omega, hq2_up⟩), ?_⟩
          exact (hM.adj_neg (q.1, ⟨q.2.1 + 1, hq2_add⟩) q
            ((gridAdj_iff_cases (q.1, ⟨q.2.1 + 1, hq2_add⟩) q).mpr (Or.inr ⟨rfl, Or.inr rfl⟩))).ne
        · have hqrow : q ∈ zeroRowsOfSet φ (flagBand kMax lo hi) := (hrow_iff q).mpr
            (by simp only [hq1_zero, zero_add]; exact ⟨by omega, by omega, by omega⟩)
          rcases hcol1_or with h2 | hdiag_q; · omega
          · exact ⟨q, hqrow, hdiag_q q hqrow⟩
  · have hq1_sub : q.1.1 - 1 < m := by omega
    refine ⟨(⟨q.1.1 - 1, hq1_sub⟩, q.2), (hrow_iff _).mpr
      (by dsimp; have h1 : q.1.1 - 1 + 1 = q.1.1 := by omega
          simp only [h1]; exact ⟨hq1, hq2l, hq2u⟩), ?_⟩
    exact (hM.adj_neg (⟨q.1.1 - 1, hq1_sub⟩, q.2) q
      ((gridAdj_iff_cases (⟨q.1.1 - 1, hq1_sub⟩, q.2) q).mpr
        (Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩))).ne

private lemma flagBand_zero_of_col0 {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (kMax : ℕ) (lo hi : ℕ → ℕ)
    (hcol0 : ∀ (j : ℕ) (hj : j < n), lo 0 ≤ j → j < hi 0 → φ (⟨0, hm⟩, ⟨j, hj⟩) = 0)
    (hstep_lo : ∀ i, i + 1 < kMax → (lo (i + 1) = 0 ∧ lo i = 0) ∨ lo i + 1 ≤ lo (i + 1))
    (hstep_hi : ∀ i, i + 1 < kMax → (hi (i + 1) = n ∧ hi i = n) ∨ hi (i + 1) + 1 ≤ hi i) :
    ∀ p ∈ flagBand kMax lo hi, φ p = 0 := by
  have hin : ∀ (i : ℕ) (hi_m : i < m) (j : ℕ) (hj : j < n),
      i < kMax → lo i ≤ j → j < hi i → φ (⟨i, hi_m⟩, ⟨j, hj⟩) = 0 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi_m j hj hik hlo hhi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hcol0 j hj hlo hhi
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
        simp only [Nat.succ_eq_add_one] at hi_m hik hlo hhi
        have hlo_prev : lo i' ≤ j := by rcases hstep_lo i' hik with ⟨_, h0⟩ | h1 <;> omega
        have hhi_prev : j < hi i' := by rcases hstep_hi i' hik with ⟨_, hn⟩ | h1 <;> omega
        have hst := hM.three_neighbors ⟨i', by omega⟩ ⟨j, hj⟩
          (ih i' (by omega) (by omega) j hj (by omega) hlo_prev hhi_prev)
        have hL : (if h : 0 < i' then φ (⟨i' - 1, by omega⟩, ⟨j, hj⟩) else 0) = 0 := by
          split_ifs with hi0'
          · have hsub : i' - 1 + 1 = i' := by omega
            have h1 := hstep_lo (i' - 1) (by omega); have h2 := hstep_hi (i' - 1) (by omega)
            rw [hsub] at h1 h2
            exact ih (i' - 1) (by omega) (by omega) j hj
              (by omega) (by omega) (by omega)
          · rfl
        have hD : (if h : 0 < j then φ (⟨i', by omega⟩, ⟨j - 1, by omega⟩) else 0) = 0 := by
          split_ifs
          · have := hstep_lo i' hik
            exact ih i' (by omega) (by omega) (j - 1) (by omega)
              (by omega) (by omega) (by omega)
          · rfl
        have hU : (if h : j + 1 < n then φ (⟨i', by omega⟩, ⟨j + 1, h⟩) else 0) = 0 := by
          split_ifs with hj1
          · have := hstep_hi i' hik
            exact ih i' (by omega) (by omega) (j + 1) hj1 (by omega) (by omega) (by omega)
          · rfl
        have hR := hst.1 ⟨hL, hD, hU⟩
        dsimp only at hR; simp only [hi_m, ↓reduceDIte] at hR; exact hR
  exact fun p hp ↦ hin p.1.1 p.1.2 p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2

private lemma flagBand_lower_diag_ne_zero {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (kMax : ℕ) (lo hi : ℕ → ℕ)
    (hzero : ∀ p ∈ flagBand kMax lo hi, φ p = 0)
    (hlo0 : 0 < lo 0) (hlo0_le : lo 0 ≤ n) (hstep_lo : ∀ i, i + 1 < kMax → lo (i + 1) = lo i + 1)
    (hgap : ∀ i, i + 1 < kMax → lo i + 1 < hi i) (hinit : φ (⟨0, hm⟩, ⟨lo 0 - 1, by omega⟩) ≠ 0) :
    ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : lo i - 1 < n),
      φ (⟨i, hi_m⟩, ⟨lo i - 1, hj⟩) ≠ 0 := by
  have _ := hlo0_le
  have hlo_ge0 : ∀ j < kMax, lo 0 ≤ lo j := by
    intro j; induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hjk; have := ih (by omega); have := hstep_lo j hjk; omega
  intro i; induction i with
  | zero => intro _ _ _; exact hinit
  | succ i ih =>
    intro hi_m hik hj h0
    have hloi : 0 < lo i := by have := hlo_ge0 i (by omega); omega
    have hlo_lt_n : lo i < n := by have := hstep_lo i hik; omega
    have hst := hM.three_neighbors ⟨i, by omega⟩ ⟨lo i, hlo_lt_n⟩
      (hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; have := hgap i hik; omega⟩)
    have hL : (if h : 0 < i then φ (⟨i - 1, by omega⟩, ⟨lo i, hlo_lt_n⟩) else 0) = 0 :=
      dite_eq_right_iff.mpr fun _ ↦ by
        have hsub : i - 1 + 1 = i := by omega
        have h1 := hstep_lo (i - 1) (by omega); have h2 := hgap (i - 1) (by omega)
        rw [hsub] at h1; exact hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    have hR : (if h : i + 1 < m then φ (⟨i + 1, h⟩, ⟨lo i, hlo_lt_n⟩) else 0) = 0 :=
      dite_eq_right_iff.mpr fun _ ↦ by
        have heq : (⟨lo i, hlo_lt_n⟩ : Fin n) = ⟨lo (i + 1) - 1, hj⟩ :=
          Fin.ext (by have := hstep_lo i hik; simp; omega)
        rw [heq]; exact h0
    have hD := hst.2.2.2 ⟨hL, hR, dite_eq_right_iff.mpr fun _ ↦
      hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; have := hgap i hik; omega⟩⟩
    dsimp only at hD; split_ifs at hD; exact ih (by omega) (by omega) (by omega) hD

private lemma flagBand_upper_diag_ne_zero {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (kMax : ℕ) (lo hi : ℕ → ℕ)
    (hzero : ∀ p ∈ flagBand kMax lo hi, φ p = 0)
    (hhi0 : hi 0 < n) (hstep_hi : ∀ i, i + 1 < kMax → hi (i + 1) + 1 = hi i)
    (hgap : ∀ i, i + 1 < kMax → lo i + 1 < hi i) (hinit : φ (⟨0, hm⟩, ⟨hi 0, hhi0⟩) ≠ 0) :
    ∀ (i : ℕ) (hi_m : i < m) (_hik : i < kMax) (hj : hi i < n),
      φ (⟨i, hi_m⟩, ⟨hi i, hj⟩) ≠ 0 := by
  have hhi_le0 : ∀ j < kMax, hi j ≤ hi 0 := by
    intro j; induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hjk; have := ih (by omega); have := hstep_hi j hjk; omega
  intro i; induction i with
  | zero => intro _ _ _; exact hinit
  | succ i ih =>
    intro hi_m hik hj h0
    have hgap_i := hgap i hik
    have hhi_lt_n : hi i < n := by have := hhi_le0 i (by omega); omega
    have hst := hM.three_neighbors ⟨i, by omega⟩ ⟨hi i - 1, by omega⟩
      (hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
    have hL : (if h : 0 < i then φ (⟨i - 1, by omega⟩, ⟨hi i - 1, by omega⟩) else 0) = 0 :=
      dite_eq_right_iff.mpr fun _ ↦ by
        have hsub : i - 1 + 1 = i := by omega
        have h1 := hstep_hi (i - 1) (by omega); have h2 := hgap (i - 1) (by omega)
        rw [hsub] at h1; exact hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    have hR : (if h : i + 1 < m then φ (⟨i + 1, h⟩, ⟨hi i - 1, by omega⟩) else 0) = 0 :=
      dite_eq_right_iff.mpr fun _ ↦ by
        have heq : (⟨hi i - 1, by omega⟩ : Fin n) = ⟨hi (i + 1), hj⟩ :=
          Fin.ext (by have := hstep_hi i hik; simp; omega)
        rw [heq]; exact h0
    have hU := hst.2.2.1 ⟨hL, hR, dite_eq_right_iff.mpr fun _ ↦
      hzero _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
    dsimp only at hU; split_ifs at hU
    · have heq : (⟨hi i - 1 + 1, by omega⟩ : Fin n) = ⟨hi i, hhi_lt_n⟩ := Fin.ext (by simp; omega)
      rw [heq] at hU; exact ih (by omega) (by omega) hhi_lt_n hU
    · omega

private lemma stencil_right_ne_of_up_ne {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (i : ℕ) (hi1 : i + 1 < m) (j : ℕ) (hj1 : j + 1 < n)
    (hcenter : φ (⟨i, by omega⟩, ⟨j, by omega⟩) = 0)
    (hleft : ∀ h : 0 < i, φ (⟨i - 1, by omega⟩, ⟨j, by omega⟩) = 0)
    (hdown : ∀ h : 0 < j, φ (⟨i, by omega⟩, ⟨j - 1, by omega⟩) = 0)
    (hup : φ (⟨i, by omega⟩, ⟨j + 1, hj1⟩) ≠ 0) : φ (⟨i + 1, hi1⟩, ⟨j, by omega⟩) ≠ 0 := by
  intro h0
  have hst := hM.three_neighbors ⟨i, by omega⟩ ⟨j, by omega⟩ hcenter
  dsimp only at hst
  have hU := hst.2.2.1 ⟨by split_ifs with hi0; exacts [hleft hi0, rfl],
    by simp only [hi1, ↓reduceDIte]; exact h0, by split_ifs with hj0; exacts [hdown hj0, rfl]⟩
  simp only [hj1, ↓reduceDIte] at hU; exact hup hU

private lemma stencil_right_ne_of_down_ne {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (i : ℕ) (hi1 : i + 1 < m) (j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (hcenter : φ (⟨i, by omega⟩, ⟨j, hjn⟩) = 0)
    (hleft : ∀ h : 0 < i, φ (⟨i - 1, by omega⟩, ⟨j, hjn⟩) = 0)
    (hup : ∀ h : j + 1 < n, φ (⟨i, by omega⟩, ⟨j + 1, h⟩) = 0)
    (hdown : φ (⟨i, by omega⟩, ⟨j - 1, by omega⟩) ≠ 0) : φ (⟨i + 1, hi1⟩, ⟨j, hjn⟩) ≠ 0 := by
  intro h0
  have hst := hM.three_neighbors ⟨i, by omega⟩ ⟨j, hjn⟩ hcenter
  dsimp only at hst
  have hD := hst.2.2.2 ⟨by split_ifs with hi0; exacts [hleft hi0, rfl],
    by simp only [hi1, ↓reduceDIte]; exact h0, by split_ifs with hj1; exacts [hup hj1, rfl]⟩
  simp only [hj0, ↓reduceDIte] at hD; exact hdown hD

/-! ### 2. Unified Flag `F_γ` and General Stencil Properties -/

/-- Unified flag `F_γ` associated to a first-column zero-valued interval
`γ = {(0, j) | t₀ ≤ j < t₀ + s}`. -/
@[expose] def flagOfInterval {m : ℕ} (n t₀ s : ℕ) : Set (Fin m × Fin n) :=
  if t₀ = 0 then flagBottomCorner s
  else if t₀ + s = n then flagTopCorner n s
  else if Even s then flagInteriorEven t₀ s
  else flagInteriorOdd t₀ s

theorem flagOfInterval_def {m : ℕ} (n t₀ s : ℕ) :
    (flagOfInterval n t₀ s : Set (Fin m × Fin n)) =
      if t₀ = 0 then flagBottomCorner s
      else if t₀ + s = n then flagTopCorner n s
      else if Even s then flagInteriorEven t₀ s
      else flagInteriorOdd t₀ s :=
  rfl

private def flagParams (n t₀ s : ℕ) : ℕ × ℕ × ℕ :=
  if t₀ = 0 then (s, 0, 1)
  else if t₀ + s = n then (s, 1, 0)
  else if Even s then (s / 2, 1, 1)
  else ((s + 1) / 2, 1, 1)

private lemma mem_flagOfInterval_iff_params {m n t₀ s : ℕ} (p : Fin m × Fin n) :
    p ∈ (flagOfInterval n t₀ s : Set (Fin m × Fin n)) ↔
      p.1.1 < (flagParams n t₀ s).1 ∧
        t₀ + (flagParams n t₀ s).2.1 * p.1.1 ≤ p.2.1 ∧
        p.2.1 < t₀ + s - (flagParams n t₀ s).2.2 * p.1.1 := by
  simp only [flagOfInterval, flagParams]
  split_ifs with ht0 htop heven
  · simp only [mem_flagBottomCorner_iff]; omega
  · simp only [mem_flagTopCorner_iff]; have := p.2.2; omega
  · obtain ⟨k, rfl⟩ := heven; simp only [mem_flagInteriorEven_iff]; omega
  · simp only [mem_flagInteriorOdd_iff]; omega

/-- Two disjoint first-column intervals yield disjoint flags. -/
theorem disjoint_flagOfInterval {m n t₁ s₁ t₂ s₂ : ℕ}
    (hdisj : t₁ + s₁ ≤ t₂ ∨ t₂ + s₂ ≤ t₁) :
    Disjoint (flagOfInterval n t₁ s₁ : Set (Fin m × Fin n)) (flagOfInterval n t₂ s₂) := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  obtain ⟨_, h1l, h1u⟩ := (mem_flagOfInterval_iff_params p).mp hp1
  obtain ⟨_, h2l, h2u⟩ := (mem_flagOfInterval_iff_params p).mp hp2; omega

/-- Every flag `flagOfInterval n t₀ s` with `s < n ≤ m` lies inside `O_m = rowsExceptLastCol m n`.
-/
theorem flagOfInterval_subset_rowsExceptLastCol
    {m n t₀ s : ℕ} (hsn : s < n) (hnm : n ≤ m) :
    (flagOfInterval n t₀ s : Set (Fin m × Fin n)) ⊆ rowsExceptLastCol m n := by
  intro p hp; obtain ⟨hp1, _, _⟩ := (mem_flagOfInterval_iff_params p).mp hp
  dsimp only [flagParams] at hp1
  split_ifs at hp1 <;> simp only [mem_rowsExceptLastCol_iff] <;> omega

/-- Every node in `flagOfInterval n t₀ s` vanishes when `IsCol0ZeroInterval hm φ t₀ s`. -/
theorem IsStencilOp.flagOfInterval_zero {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    ∀ p ∈ (flagOfInterval n t₀ s : Set (Fin m × Fin n)), φ p = 0 := by
  have hzero : ∀ p ∈ flagBand (flagParams n t₀ s).1
      (fun i ↦ t₀ + (flagParams n t₀ s).2.1 * i)
      (fun i ↦ t₀ + s - (flagParams n t₀ s).2.2 * i), φ p = 0 := by
    dsimp only [flagParams]
    split_ifs <;>
      exact flagBand_zero_of_col0 hm hM _ _ _
        (fun j hj hlo hhi ↦ by
          simp only [zero_mul, one_mul, add_zero] at hlo hhi
          exact hγ.2.1 j hj (by omega) (by omega))
        (fun i _ ↦ by dsimp only; first | left; omega | right; omega)
        (fun i _ ↦ by dsimp only; first | left; omega | right; omega)
  intro p hp
  obtain ⟨hp1, hp2l, hp2u⟩ := (mem_flagOfInterval_iff_params p).mp hp
  exact hzero p ⟨hp1, hp2l, hp2u⟩

/-- General stencil Lemma 3.12(ii) (bottom corner). -/
theorem IsStencilOp.isZeroConnectedComponent_flagBottomCorner {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ 0 s) :
    IsZeroConnectedComponent φ (flagBottomCorner s) := by
  have hzero : ∀ p ∈ flagBottomCorner s, φ p = 0 := fun p hp ↦
    flagBand_zero_of_col0 hm hM s (fun _ ↦ 0) (fun i ↦ s - i)
      (fun j hj _ _ ↦ hγ.2.1 j hj (Nat.zero_le _) (by omega))
      (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩) (fun _ _ ↦ Or.inr (by omega)) p ⟨hp.1, Nat.zero_le _, hp.2⟩
  have hdiag := flagBand_upper_diag_ne_zero hm hM s (fun _ ↦ 0) (fun i ↦ s - i)
    (fun p hp ↦ hzero p ⟨hp.1, hp.2.2⟩) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.2 (by omega) (by convert h0 using 2; ext <;> simp))
  have htipR : φ (⟨s, by omega⟩, ⟨0, by omega⟩) ≠ 0 := by
    have h0 := stencil_right_ne_of_up_ne hM (s - 1) (by omega) 0 (by omega)
      (hzero (⟨s - 1, by omega⟩, ⟨0, by omega⟩) ⟨by dsimp; omega, by dsimp; omega⟩)
      (fun _ ↦ hzero (⟨s - 1 - 1, by omega⟩, ⟨0, by omega⟩) ⟨by dsimp; omega, by dsimp; omega⟩)
      (fun _ ↦ by omega)
      (by have hd := hdiag (s - 1) (by omega) (by omega) (by omega)
          convert hd using 2; ext <;> simp; omega)
    convert h0 using 2; ext <;> simp; omega
  have hres := isZeroConnectedComponent_flagBand hm s (fun _ ↦ 0) (fun i ↦ s - i) (by omega)
    (by omega) (by omega) (fun _ _ ↦ by omega)
    (isZeroConnectedSet_flagBand hm s (fun _ ↦ 0) (fun i ↦ s - i) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by omega) (fun p hp ↦ hzero p ⟨hp.1, hp.2.2⟩))
    (Or.inl fun _ _ ↦ rfl) (Or.inr ⟨hsn, fun _ _ ↦ by omega, hdiag⟩)
    (fun _ _ _ _ ↦ by convert htipR using 2; ext <;> simp; omega)
  have heq_set : @flagBand m n s (fun _ ↦ 0) (fun i ↦ s - i) = flagBottomCorner s := by
    ext p; exact ⟨fun hp ↦ ⟨hp.1, hp.2.2⟩, fun hp ↦ ⟨hp.1, Nat.zero_le _, hp.2⟩⟩
  rwa [heq_set] at hres

/-- General stencil Lemma 3.12(ii) (top corner). -/
theorem IsStencilOp.isZeroConnectedComponent_flagTopCorner {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s = n)
    (hnm : n ≤ m) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    IsZeroConnectedComponent φ (flagTopCorner n s) := by
  have hzero : ∀ p ∈ flagTopCorner n s, φ p = 0 := fun p hp ↦
    flagBand_zero_of_col0 hm hM s (fun i ↦ n - s + i) (fun _ ↦ n)
      (fun j hj _ _ ↦ hγ.2.1 j hj (by omega) (by omega))
      (fun _ _ ↦ Or.inr (by omega)) (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩) p ⟨hp.1, hp.2, p.2.2⟩
  have hdiag := flagBand_lower_diag_ne_zero hm hM s (fun i ↦ n - s + i) (fun _ ↦ n)
    (fun p hp ↦ hzero p ⟨hp.1, hp.2.1⟩) (by omega) (by omega) (fun _ _ ↦ by omega)
    (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.1 ht₀ (by omega) (by convert h0 using 2; ext <;> simp; omega))
  have htipR : φ (⟨s, by omega⟩, ⟨n - 1, by omega⟩) ≠ 0 := by
    have h0 := stencil_right_ne_of_down_ne hM (s - 1) (by omega) (n - 1) (by omega) (by omega)
      (hzero (⟨s - 1, by omega⟩, ⟨n - 1, by omega⟩) ⟨by dsimp; omega, by dsimp; omega⟩)
      (fun _ ↦ hzero (⟨s - 1 - 1, by omega⟩, ⟨n - 1, by omega⟩) ⟨by dsimp; omega, by dsimp; omega⟩)
      (fun _ ↦ by omega)
      (by have hd := hdiag (s - 1) (by omega) (by omega) (by omega)
          convert hd using 2; ext <;> simp; omega)
    convert h0 using 2; ext <;> simp; omega
  have hres := isZeroConnectedComponent_flagBand hm s (fun i ↦ n - s + i) (fun _ ↦ n)
    (by omega) (by omega) (by omega) (fun _ _ ↦ le_rfl)
    (isZeroConnectedSet_flagBand hm s (fun i ↦ n - s + i) (fun _ ↦ n)
      (fun _ _ ↦ by omega) (fun _ _ ↦ le_rfl) (fun p hp ↦ hzero p ⟨hp.1, hp.2.1⟩))
    (Or.inr ⟨by omega, fun _ _ ↦ by omega, hdiag⟩) (Or.inl fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by convert htipR using 2; ext <;> simp; omega)
  have heq_set : @flagBand m n s (fun i ↦ n - s + i) (fun _ ↦ n) = flagTopCorner n s := by
    ext p; exact ⟨fun hp ↦ ⟨hp.1, hp.2.1⟩, fun hp ↦ ⟨hp.1, hp.2, p.2.2⟩⟩
  rwa [heq_set] at hres

/-- General stencil Lemma 3.12(iii) (interior even). -/
theorem IsStencilOp.isZeroConnectedComponent_flagInteriorEven {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s < n)
    (hnm : n ≤ m) (heven : Even s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    IsZeroConnectedComponent φ (flagInteriorEven t₀ s) := by
  obtain ⟨k, rfl⟩ := heven
  have hzero : ∀ p ∈ flagInteriorEven t₀ (k + k), φ p = 0 := flagBand_zero_of_col0 hm hM
    ((k + k) / 2) (fun i ↦ t₀ + i) (fun i ↦ t₀ + (k + k) - i)
    (fun j hj _ _ ↦ hγ.2.1 j hj (by omega) (by omega))
    (fun _ _ ↦ Or.inr (by omega)) (fun _ _ ↦ Or.inr (by omega))
  have hloDiag := flagBand_lower_diag_ne_zero hm hM ((k + k) / 2) (fun i ↦ t₀ + i)
    (fun i ↦ t₀ + (k + k) - i) hzero (by omega) (by omega) (fun _ _ ↦ by omega)
    (fun _ _ ↦ by omega) (fun h0 ↦ hγ.2.2.1 ht₀ (by omega) (by convert h0 using 2))
  have hhiDiag := flagBand_upper_diag_ne_zero hm hM ((k + k) / 2) (fun i ↦ t₀ + i)
    (fun i ↦ t₀ + (k + k) - i) hzero (by omega) (fun _ _ ↦ by omega)
    (fun _ _ ↦ by omega) (fun h0 ↦ hγ.2.2.2 ht₀s (by convert h0 using 2))
  have hmemF : ∀ {a b : ℕ} (ha : a < m) (hb : b < n), a < (k + k) / 2 → t₀ + a ≤ b →
      b < t₀ + (k + k) - a → (⟨a, ha⟩, ⟨b, hb⟩) ∈ flagInteriorEven t₀ (k + k) :=
    fun _ _ h1 h2 h3 ↦ ⟨h1, h2, h3⟩
  have htipR1 : φ (⟨(k + k) / 2, by omega⟩, ⟨t₀ + (k + k) / 2 - 1, by omega⟩) ≠ 0 := by
    have h0 := stencil_right_ne_of_down_ne hM ((k + k) / 2 - 1) (by omega) (t₀ + (k + k) / 2 - 1)
      (by omega) (by omega) (hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (fun _ ↦ hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (fun _ ↦ hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (by have hd := hloDiag ((k + k) / 2 - 1) (by omega) (by omega) (by omega)
          convert hd using 2; ext <;> simp; omega)
    convert h0 using 2; ext <;> simp; omega
  have htipR2 : φ (⟨(k + k) / 2, by omega⟩, ⟨t₀ + (k + k) / 2, by omega⟩) ≠ 0 := by
    have h0 := stencil_right_ne_of_up_ne hM ((k + k) / 2 - 1) (by omega) (t₀ + (k + k) / 2)
      (by omega) (hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (fun _ ↦ hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (fun _ ↦ hzero _ (hmemF _ _ (by omega) (by omega) (by omega)))
      (by have hd := hhiDiag ((k + k) / 2 - 1) (by omega) (by omega) (by omega)
          convert hd using 2; ext <;> simp; omega)
    convert h0 using 2; ext <;> simp; omega
  exact isZeroConnectedComponent_flagBand hm ((k + k) / 2) (fun i ↦ t₀ + i)
    (fun i ↦ t₀ + (k + k) - i) (by omega) (by omega) (by omega) (fun _ _ ↦ by omega)
    (isZeroConnectedSet_flagBand hm ((k + k) / 2) (fun i ↦ t₀ + i) (fun i ↦ t₀ + (k + k) - i)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) hzero)
    (Or.inr ⟨by omega, fun _ _ ↦ by omega, hloDiag⟩)
    (Or.inr ⟨by omega, fun _ _ ↦ by omega, hhiDiag⟩)
    (fun j _ _ _ ↦ by
      by_cases h1 : j = t₀ + (k + k) / 2 - 1
      · convert htipR1 using 2; ext <;> simp [h1]
      · convert htipR2 using 2; ext <;> simp; omega)

/-- General stencil Lemma 3.12(iv) (interior odd). -/
theorem IsStencilOp.isZeroConnectedSet_flagInteriorOdd {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n)
    (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    IsZeroConnectedSet φ (flagInteriorOdd t₀ s) ∧
      (∀ p ∈ flagInteriorOdd t₀ s, p.1.1 = (s - 1) / 2 →
        p = (flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
          (by have := Nat.div_le_self (s - 1) 2; omega) : Fin m × Fin n)) := by
  obtain ⟨k, rfl⟩ := hodd
  have hzero : ∀ p ∈ flagInteriorOdd t₀ (2 * k + 1), φ p = 0 :=
    flagBand_zero_of_col0 hm hM ((2 * k + 1 + 1) / 2)
      (fun i ↦ t₀ + i) (fun i ↦ t₀ + (2 * k + 1) - i)
      (fun j hj _ _ ↦ hγ.2.1 j hj (by omega) (by omega))
      (fun _ _ ↦ Or.inr (by omega)) (fun _ _ ↦ Or.inr (by omega))
  refine ⟨isZeroConnectedSet_flagBand hm ((2 * k + 1 + 1) / 2)
      (fun i ↦ t₀ + i) (fun i ↦ t₀ + (2 * k + 1) - i)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) hzero, ?_⟩
  intro p hp hpi; ext; · exact hpi
  · rw [flagTip_def]; dsimp; rcases hp with ⟨_, hp2l, hp2u⟩; omega

private lemma flagBand_interior_props {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s kMax : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s < n)
    (_hnm : n ≤ m) (hk1 : s ≤ 2 * kMax) (hk2 : 2 * kMax ≤ s + 1) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    (hzero : ∀ p ∈ flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i), φ p = 0) :
    (∀ p : Fin m × Fin n,
        p ∈ zeroRowsOfSet φ (flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i)) ↔
          p.1.1 + 1 < kMax ∧ t₀ + (p.1.1 + 1) ≤ p.2.1 ∧ p.2.1 < t₀ + s - (p.1.1 + 1)) ∧
      colSupportOfRows M
        (zeroRowsOfSet φ (flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i))) ⊆
        flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i) ∧
      ((2 ≤ kMax ∧ t₀ + 1 < t₀ + s - 1 ∧
          (t₀ + 1 + 2 ≤ t₀ + s - 1 ∨
            ∀ p ∈ zeroRowsOfSet φ (flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i)),
              M p p ≠ 0)) →
        colSupportOfRows M
          (zeroRowsOfSet φ (flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i))) =
          flagBand kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i)) := by
  have hlo := flagBand_lower_diag_ne_zero hm hM kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i) hzero
    (by omega) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.1 ht₀ (by omega) (by convert h0 using 2))
  have hhi := flagBand_upper_diag_ne_zero hm hM kMax (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i) hzero
    (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.2 ht₀s (by convert h0 using 2))
  exact flagBand_zeroRows_and_colSupport hM kMax (fun i ↦ t₀ + i)
    (fun i ↦ t₀ + s - i) (by omega) (fun _ _ ↦ by omega) hzero
    (Or.inr ⟨by omega, fun _ _ ↦ by omega, hlo⟩) (Or.inr ⟨by omega, fun _ _ ↦ by omega, hhi⟩)
    (fun ⟨h1, _⟩ ↦ by have := h1 0 (by omega); omega) (Or.inr ⟨by omega, by omega, by omega⟩)

/-- Row characterization and column-support containment for `flagInteriorOdd t₀ s` under any
5-point stencil operator `M`. -/
theorem IsStencilOp.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n)
    (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    (∀ p : Fin m × Fin n, p ∈ zeroRowsOfSet φ (flagInteriorOdd t₀ s) ↔
      p.1.1 + 1 < (s + 1) / 2 ∧ t₀ + p.1.1 + 1 ≤ p.2.1 ∧ p.2.1 + 1 < t₀ + s - p.1.1) ∧
    colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) ⊆ flagInteriorOdd t₀ s := by
  obtain ⟨k, rfl⟩ := hodd
  have hres := flagBand_interior_props hm hM ht₀ (by omega) ht₀s hnm (by omega) (by omega) hγ
    (hM.isZeroConnectedSet_flagInteriorOdd hm ht₀ hs3 ht₀s hnm ⟨k, rfl⟩ hγ).1.1
  refine ⟨fun p ↦ ?_, hres.2.1⟩
  change p ∈ zeroRowsOfSet φ
    (flagBand ((2 * k + 1 + 1) / 2) (fun i ↦ t₀ + i) (fun i ↦ t₀ + (2 * k + 1) - i)) ↔ _
  rw [hres.1]; omega

private lemma flagBottomCorner_colSupport {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ 0 s) :
    colSupportOfRows M (zeroRowsOfSet φ (flagBottomCorner s)) ⊆ flagBottomCorner s ∧
      (3 ≤ s → colSupportOfRows M (zeroRowsOfSet φ (flagBottomCorner s)) = flagBottomCorner s) := by
  have hzero := (hM.isZeroConnectedComponent_flagBottomCorner hm hs2 hsn hnm hγ).1.1
  have hdiag := flagBand_upper_diag_ne_zero hm hM s (fun _ ↦ 0) (fun i ↦ s - i)
    (fun p hp ↦ hzero p ⟨hp.1, hp.2.2⟩) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.2 (by omega) (by convert h0 using 2; ext <;> simp))
  have hres := flagBand_zeroRows_and_colSupport hM s (fun _ ↦ 0) (fun i ↦ s - i) (by omega)
    (fun _ _ ↦ by omega) (fun p hp ↦ hzero p ⟨hp.1, hp.2.2⟩) (Or.inl fun _ _ ↦ rfl)
    (Or.inr ⟨hsn, fun _ _ ↦ by omega, hdiag⟩)
    (fun ⟨_, h2⟩ ↦ by have := h2 0 (by omega); omega) (Or.inl (by omega))
  have heq : @flagBand m n s (fun _ ↦ 0) (fun i ↦ s - i) = flagBottomCorner s := by
    ext p; exact ⟨fun hp ↦ ⟨hp.1, hp.2.2⟩, fun hp ↦ ⟨hp.1, Nat.zero_le _, hp.2⟩⟩
  rw [heq] at hres
  exact ⟨hres.2.1, fun hs3 ↦ hres.2.2 ⟨by omega, by omega, Or.inl (by omega)⟩⟩

private lemma flagTopCorner_colSupport {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s = n)
    (hnm : n ≤ m) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    colSupportOfRows M (zeroRowsOfSet φ (flagTopCorner n s)) ⊆ flagTopCorner n s ∧
      (3 ≤ s → colSupportOfRows M (zeroRowsOfSet φ (flagTopCorner n s)) = flagTopCorner n s) := by
  have hzero := (hM.isZeroConnectedComponent_flagTopCorner hm ht₀ hs2 ht₀s hnm hγ).1.1
  have hdiag := flagBand_lower_diag_ne_zero hm hM s (fun i ↦ n - s + i) (fun _ ↦ n)
    (fun p hp ↦ hzero p ⟨hp.1, hp.2.1⟩) (by omega) (by omega) (fun _ _ ↦ by omega)
    (fun _ _ ↦ by omega)
    (fun h0 ↦ hγ.2.2.1 ht₀ (by omega) (by convert h0 using 2; ext <;> simp; omega))
  have hres := flagBand_zeroRows_and_colSupport hM s (fun i ↦ n - s + i) (fun _ ↦ n) (by omega)
    (fun _ _ ↦ le_rfl) (fun p hp ↦ hzero p ⟨hp.1, hp.2.1⟩)
    (Or.inr ⟨by omega, fun _ _ ↦ by omega, hdiag⟩) (Or.inl fun _ _ ↦ rfl)
    (fun ⟨h1, _⟩ ↦ by have := h1 0 (by omega); omega) (Or.inl (by omega))
  have heq : @flagBand m n s (fun i ↦ n - s + i) (fun _ ↦ n) = flagTopCorner n s := by
    ext p; exact ⟨fun hp ↦ ⟨hp.1, hp.2.1⟩, fun hp ↦ ⟨hp.1, hp.2, p.2.2⟩⟩
  rw [heq] at hres
  exact ⟨hres.2.1, fun hs3 ↦ hres.2.2 ⟨by omega, by omega, Or.inl (by omega)⟩⟩

/-- Unified column-support containment `colSupportOfRows M (zeroRowsOfSet φ (flagOfInterval n t₀ s))
⊆ flagOfInterval n t₀ s` for all `2 ≤ s < n ≤ m` under any 5-point stencil operator `M`. -/
theorem IsStencilOp.colSupportOfRows_flagOfInterval_subset {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    colSupportOfRows M (zeroRowsOfSet φ (flagOfInterval n t₀ s)) ⊆ flagOfInterval n t₀ s := by
  have hle := hγ.1
  simp only [flagOfInterval]
  split_ifs with ht0 htop heven
  · subst ht0; exact (flagBottomCorner_colSupport hm hM hs2 hsn hnm hγ).1
  · exact (flagTopCorner_colSupport hm hM (by omega) hs2 htop hnm hγ).1
  · obtain ⟨k, rfl⟩ := heven
    exact (flagBand_interior_props hm hM (by omega) hs2 (by omega) hnm (by omega) (by omega) hγ
      (hM.isZeroConnectedComponent_flagInteriorEven hm (by omega) hs2 (by omega) hnm ⟨k, rfl⟩
        hγ).1.1).2.1
  · have hodd : Odd s := Nat.not_even_iff_odd.mp heven
    exact (hM.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset hm (by omega)
      (by obtain ⟨k, rfl⟩ := hodd; omega) (by omega) hnm hodd hγ).2

private lemma not_adj_zero_of_isZeroConnectedComponent {m n : ℕ} {φ : Fin m × Fin n → ℝ}
    {F : Set (Fin m × Fin n)} (hcomp : IsZeroConnectedComponent φ F) {p' q : Fin m × Fin n}
    (hp'_zero : φ p' = 0) (hp'_not : p' ∉ F) (hqF : q ∈ F) (hadj' : GridAdj q p') : False :=
  hp'_not (hcomp.2 (insert p' F)
    ⟨fun r hr ↦ Or.elim hr (fun h ↦ h ▸ hp'_zero) (hcomp.1.1 r),
     fun r hr u hu ↦ by
       have hconn_p' := zeroConnected_of_adj (hcomp.1.1 q hqF) hp'_zero hadj'
       rcases hr with rfl | hr <;> rcases hu with rfl | hu
       · exact zeroConnected_refl hp'_zero
       · exact zeroConnected_trans (zeroConnected_symm hconn_p') (hcomp.1.2 q hqF u hu)
       · exact zeroConnected_trans (hcomp.1.2 r hr q hqF) hconn_p'
       · exact hcomp.1.2 r hr u hu⟩
    (subset_insert _ _) ▸ mem_insert _ _)

/-- Boundary interaction between `flagOfInterval n t₀ s` and any external zero-valued node
`p' ∉ flagOfInterval n t₀ s`: if `M p' q ≠ 0` for some `q ∈ flagOfInterval n t₀ s`, then
`(t₀, s)` is an interior odd interval (`0 < t₀`, `t₀ + s < n`, `Odd s`, `3 ≤ s`) and
`q = flagTip t₀ s`. -/
theorem IsStencilOp.external_zero_neighbor_of_flagOfInterval {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ t₀ s)
    {p' q : Fin m × Fin n} (hp'_zero : φ p' = 0) (hp'_not : p' ∉ flagOfInterval n t₀ s)
    (hqF : q ∈ flagOfInterval n t₀ s) (hMpq : M p' q ≠ 0) :
    ∃ (_ht₀ : 0 < t₀) (_ht₀s : t₀ + s < n) (_hodd : Odd s) (_hs3 : 3 ≤ s),
      q = flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
        (by have := Nat.div_le_self (s - 1) 2; omega) := by
  have hle := hγ.1
  have hpq_ne : p' ≠ q := fun h ↦ hp'_not (h ▸ hqF)
  have hadj : GridAdj p' q := by_contra fun hnadj ↦ hMpq (hM.not_adj_zero p' q hpq_ne hnadj)
  have hadj' : GridAdj q p' := gridAdj_symm hadj
  by_cases ht0 : t₀ = 0
  · subst ht0; simp only [flagOfInterval, ↓reduceIte] at hqF hp'_not
    exact (not_adj_zero_of_isZeroConnectedComponent
      (hM.isZeroConnectedComponent_flagBottomCorner hm hs2 hsn hnm hγ) hp'_zero hp'_not hqF
      hadj').elim
  · by_cases htop : t₀ + s = n
    · simp only [flagOfInterval, ht0, htop, ↓reduceIte] at hqF hp'_not
      exact (not_adj_zero_of_isZeroConnectedComponent
        (hM.isZeroConnectedComponent_flagTopCorner hm (by omega) hs2 htop hnm hγ) hp'_zero hp'_not
        hqF hadj').elim
    · by_cases heven : Even s
      · simp only [flagOfInterval, ht0, htop, heven, ↓reduceIte] at hqF hp'_not
        exact (not_adj_zero_of_isZeroConnectedComponent
          (hM.isZeroConnectedComponent_flagInteriorEven hm (by omega) hs2 (by omega) hnm heven hγ)
          hp'_zero hp'_not hqF hadj').elim
      · have hodd : Odd s := Nat.not_even_iff_odd.mp heven
        have hs3 : 3 ≤ s := by obtain ⟨k, rfl⟩ := hodd; omega
        simp only [flagOfInterval, ht0, htop, heven, ↓reduceIte] at hqF hp'_not
        have hzero : ∀ r ∈ flagInteriorOdd t₀ s, φ r = 0 :=
          (hM.isZeroConnectedSet_flagInteriorOdd hm (by omega) hs3 (by omega) hnm hodd hγ).1.1
        have hloDiag := flagBand_lower_diag_ne_zero hm hM ((s + 1) / 2)
          (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i) hzero (by omega) (by omega) (fun _ _ ↦ by omega)
          (fun _ _ ↦ by omega) (fun h0 ↦ hγ.2.2.1 (by omega) (by omega) (by convert h0 using 2))
        have hhiDiag := flagBand_upper_diag_ne_zero hm hM ((s + 1) / 2)
          (fun i ↦ t₀ + i) (fun i ↦ t₀ + s - i) hzero (by omega) (fun _ _ ↦ by omega)
          (fun _ _ ↦ by omega) (fun h0 ↦ hγ.2.2.2 (by omega) (by convert h0 using 2))
        obtain ⟨hq1, hq2l, hq2u⟩ := (mem_flagInteriorOdd_iff t₀ s q).mp hqF
        simp only [mem_flagInteriorOdd_iff, not_and, not_lt] at hp'_not
        rcases (gridAdj_iff_cases q p').mp hadj' with ⟨hp2, hR | hL⟩ | ⟨hp1, hU | hD⟩
        · rcases p' with ⟨⟨pi, hpim⟩, ⟨pj, hpjn⟩⟩
          rcases q with ⟨⟨qi, hqim⟩, ⟨qj, hqjn⟩⟩
          dsimp only at hp2 hR hq1 hq2l hq2u hp'_not
          have hpj : qj = pj := Fin.ext_iff.mp hp2
          have hq1_eq : qi = (s - 1) / 2 := by
            obtain ⟨k, rfl⟩ := hodd
            by_contra hne
            have hqi_k : qi < k := by omega
            have hq2u' : qj + qi < t₀ + (2 * k + 1) := Nat.lt_sub_iff_add_lt.mp hq2u
            by_cases htop_diag : pj = t₀ + (2 * k + 1) - pi
            · have hp'_eq : ((⟨pi, hpim⟩, ⟨pj, hpjn⟩) : Fin m × Fin n) =
                  (⟨pi, hpim⟩, ⟨t₀ + (2 * k + 1) - pi, by omega⟩) :=
                Prod.ext rfl (Fin.ext htop_diag)
              rw [hp'_eq] at hp'_zero
              exact hhiDiag pi hpim (by omega) (by omega) hp'_zero
            · have hbot_diag : pj = t₀ + pi - 1 := by
                by_contra hne_bot
                have hle' := hp'_not (by omega) (by omega)
                omega
              have hp'_eq : ((⟨pi, hpim⟩, ⟨pj, hpjn⟩) : Fin m × Fin n) =
                  (⟨pi, hpim⟩, ⟨t₀ + pi - 1, by omega⟩) :=
                Prod.ext rfl (Fin.ext hbot_diag)
              rw [hp'_eq] at hp'_zero
              exact hloDiag pi hpim (by omega) (by omega) hp'_zero
          refine ⟨by omega, by omega, hodd, hs3, ?_⟩
          exact (hM.isZeroConnectedSet_flagInteriorOdd hm (by omega) hs3 (by omega) hnm hodd hγ).2
            (⟨qi, hqim⟩, ⟨qj, hqjn⟩) hqF hq1_eq
        · have hp2' : p'.2.1 = q.2.1 := congrArg Fin.val hp2.symm
          have hq1_eq : q.1.1 = p'.1.1 + 1 := hL.symm
          have hp1_lt : p'.1.1 < (s + 1) / 2 := by omega
          have hle' := hp'_not hp1_lt (by rw [← hp2', hq1_eq] at hq2l; omega)
          rw [← hp2', hq1_eq] at hq2u; omega
        · have hp1' : p'.1.1 = q.1.1 := congrArg Fin.val hp1.symm
          have hp2_eq : p'.2.1 = t₀ + s - q.1.1 := by
            have hle' := hp'_not (by omega) (by omega); omega
          have hp'_eq : p' = (⟨q.1.1, q.1.2⟩, ⟨t₀ + s - q.1.1, by omega⟩) :=
            Prod.ext (Fin.ext hp1') (Fin.ext hp2_eq)
          rw [hp'_eq] at hp'_zero
          exact False.elim (hhiDiag q.1.1 q.1.2 hq1 (by omega) hp'_zero)
        · have hp1' : p'.1.1 = q.1.1 := congrArg Fin.val hp1.symm
          have hp2_eq : p'.2.1 = t₀ + q.1.1 - 1 := by
            by_cases hlow : t₀ + p'.1.1 ≤ p'.2.1
            · have hle' := hp'_not (by omega) hlow; omega
            · omega
          have hp'_eq : p' = (⟨q.1.1, q.1.2⟩, ⟨t₀ + q.1.1 - 1, by omega⟩) :=
            Prod.ext (Fin.ext hp1') (Fin.ext hp2_eq)
          rw [hp'_eq] at hp'_zero
          exact False.elim (hloDiag q.1.1 q.1.2 hq1 (by omega) hp'_zero)

/-! ### 3. Public Lemma 3.12(ii)–(v) and Lemma 3.14 -/

/-- **Lemma 3.12(ii) (bottom corner)**: When `t₀ = 0`, `2 ≤ s < n ≤ m`, `flagBottomCorner s` is
a zero-valued connected component of `{p | φ p = 0}`. -/
theorem isZeroConnectedComponent_flagBottomCorner {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) (hnm : n ≤ m) (hγ : IsCol0ZeroInterval hm φ 0 s) :
    IsZeroConnectedComponent φ (flagBottomCorner s) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).isZeroConnectedComponent_flagBottomCorner
    hm hs2 hsn hnm hγ

/-- **Lemma 3.12(ii) (top corner)**: When `t₀ + s = n`, `0 < t₀`, `2 ≤ s`, `n ≤ m`,
`flagTopCorner n s` is a zero-valued connected component of `{p | φ p = 0}`. -/
theorem isZeroConnectedComponent_flagTopCorner {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s = n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ t₀ s) : IsZeroConnectedComponent φ (flagTopCorner n s) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).isZeroConnectedComponent_flagTopCorner
    hm ht₀ hs2 ht₀s hnm hγ

/-- **Lemma 3.12(iii) (interior even)**: When `0 < t₀`, `t₀ + s < n ≤ m`, `2 ≤ s`, and `Even s`,
`flagInteriorEven t₀ s` is a zero-valued connected component of `{p | φ p = 0}`. -/
theorem isZeroConnectedComponent_flagInteriorEven {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs2 : 2 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (heven : Even s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    IsZeroConnectedComponent φ (flagInteriorEven t₀ s) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).isZeroConnectedComponent_flagInteriorEven
    hm ht₀ hs2 ht₀s hnm heven hγ

/-- **Lemma 3.12(iv) (interior odd)**: When `0 < t₀`, `t₀ + s < n ≤ m`, `3 ≤ s`, and `Odd s`,
`flagInteriorOdd t₀ s` is a zero-valued connected set containing `γ` and arriving at the unique
tip node `flagTip t₀ s` in column `(s - 1) / 2`. -/
theorem isZeroConnectedSet_flagInteriorOdd {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    IsZeroConnectedSet φ (flagInteriorOdd t₀ s) ∧
      (∀ p ∈ flagInteriorOdd t₀ s, p.1.1 = (s - 1) / 2 →
        p = (flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
          (by have := Nat.div_le_self (s - 1) 2; omega) : Fin m × Fin n)) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).isZeroConnectedSet_flagInteriorOdd
    hm ht₀ hs3 ht₀s hnm hodd hγ

/-- **Lemma 3.12(v) (bottom corner)**: For `3 ≤ s < n ≤ m`, `C_{F_γ} = F_γ`. -/
theorem colSupportOfRows_flagBottomCorner_eq {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {s : ℕ} (hs3 : 3 ≤ s) (hsn : s < n) (hnm : n ≤ m) (hγ : IsCol0ZeroInterval hm φ 0 s) :
    colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
      (zeroRowsOfSet φ (flagBottomCorner s)) = flagBottomCorner s :=
  (flagBottomCorner_colSupport hm (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol)
    (by omega) hsn hnm hγ).2 hs3

/-- **Lemma 3.12(v) (top corner)**: For `t₀ + s = n`, `0 < t₀`, `3 ≤ s`, `n ≤ m`,
`C_{F_γ} = F_γ`. -/
theorem colSupportOfRows_flagTopCorner_eq {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s = n) (hnm : n ≤ m)
    (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
      (zeroRowsOfSet φ (flagTopCorner n s)) = flagTopCorner n s :=
  (flagTopCorner_colSupport hm (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol)
    ht₀ (by omega) ht₀s hnm hγ).2 hs3

/-- **Lemma 3.12(v) (interior even)**: For `0 < t₀`, `t₀ + s < n ≤ m`, `3 ≤ s`, and `Even s`,
`C_{F_γ} = F_γ`. -/
theorem colSupportOfRows_flagInteriorEven_eq {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (heven : Even s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
      (zeroRowsOfSet φ (flagInteriorEven t₀ s)) = flagInteriorEven t₀ s := by
  obtain ⟨k, rfl⟩ := heven
  have hM := isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol
  exact (flagBand_interior_props hm hM ht₀ (by omega) ht₀s hnm (by omega) (by omega) hγ
    (hM.isZeroConnectedComponent_flagInteriorEven hm ht₀ (by omega) ht₀s hnm ⟨k, rfl⟩ hγ).1.1).2.2
    ⟨by omega, by omega, Or.inl (by omega)⟩

/-- Sharp column-support equality `colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) =
flagInteriorOdd t₀ s` for an interior odd flag under any 5-point stencil operator `M` whenever
`5 ≤ s` or `M ((0, t₀ + 1)) ((0, t₀ + 1)) ≠ 0`. -/
theorem IsStencilOp.colSupportOfRows_flagInteriorOdd_eq {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n)
    (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    (hsharp : 5 ≤ s ∨ M (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) ≠ 0) :
    colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) = flagInteriorOdd t₀ s := by
  obtain ⟨k, rfl⟩ := hodd
  have hres := flagBand_interior_props hm hM ht₀ (by omega) ht₀s hnm (by omega) (by omega) hγ
    (hM.isZeroConnectedSet_flagInteriorOdd hm ht₀ hs3 ht₀s hnm ⟨k, rfl⟩ hγ).1.1
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · rcases hsharp with hs5 | hdiag
    · omega
    · refine hres.2.2 ⟨by omega, by omega, Or.inr fun p hp ↦ ?_⟩
      have hp' := (hres.1 p).mp hp
      convert hdiag using 2 <;> exact Prod.ext (Fin.ext (by dsimp at hp' ⊢; omega))
        (Fin.ext (by dsimp at hp' ⊢; omega))
  · exact hres.2.2 ⟨by omega, by omega, Or.inl (by omega)⟩

/-- Exact column support `colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ 3))` in the
degenerate `s = 3` case when `M ((0, t₀ + 1)) ((0, t₀ + 1)) = 0`: the center node `(0, t₀ + 1)` is
omitted from `flagInteriorOdd t₀ 3`. -/
theorem IsStencilOp.colSupportOfRows_flagInteriorOdd_three_eq_diff_of_diag_zero {m n : ℕ}
    (hm : 0 < m) {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ : ℕ} (ht₀ : 0 < t₀) (ht₀3 : t₀ + 3 < n)
    (hnm : n ≤ m) (hγ : IsCol0ZeroInterval hm φ t₀ 3)
    (hdiag0 : M (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) = 0) :
    colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ 3)) =
      flagInteriorOdd t₀ 3 \ {(⟨0, hm⟩, ⟨t₀ + 1, by omega⟩)} := by
  let p₀ : Fin m × Fin n := (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩)
  obtain ⟨hrow_iff, hsub⟩ := hM.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset
    hm ht₀ (by decide) ht₀3 hnm ⟨1, rfl⟩ hγ
  have hrow_eq : ∀ p : Fin m × Fin n, p ∈ zeroRowsOfSet φ (flagInteriorOdd t₀ 3) ↔ p = p₀ := by
    intro p
    rw [hrow_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext (Fin.ext (by dsimp [p₀]; omega)) (Fin.ext (by dsimp [p₀]; omega))
    · rintro rfl; dsimp [p₀]; omega
  refine Subset.antisymm (fun q hq ↦ ⟨hsub hq, ?_⟩) (fun q ⟨hqF, hq_ne⟩ ↦ ?_)
  · intro hqp₀
    rw [Set.mem_singleton_iff] at hqp₀
    subst hqp₀
    rcases hq with ⟨p, hp, hMne⟩
    rw [(hrow_eq p).mp hp] at hMne
    exact hMne hdiag0
  · rw [Set.mem_singleton_iff] at hq_ne
    obtain ⟨hq1, hq2l, hq2u⟩ := (mem_flagInteriorOdd_iff t₀ 3 q).mp hqF
    have hadj : GridAdj p₀ q := by
      rw [gridAdj_iff_cases]
      by_cases hq10 : q.1.1 = 0
      · refine Or.inr ⟨Fin.ext hq10.symm, ?_⟩
        have hne2 : q.2.1 ≠ t₀ + 1 := fun h ↦
          hq_ne (Prod.ext (Fin.ext hq10) (Fin.ext h))
        dsimp [p₀]; omega
      · have hq11 : q.1.1 = 1 := by omega
        have hq21 : q.2.1 = t₀ + 1 := by omega
        exact Or.inl ⟨Fin.ext hq21.symm, Or.inl (by dsimp [p₀]; omega)⟩
    exact ⟨p₀, (hrow_eq p₀).mpr rfl, (hM.adj_neg p₀ q hadj).ne⟩

/-- For an interior odd flag (`0 < t₀`, `t₀ + s < n ≤ m`, `3 ≤ s`, `Odd s`), the column support
`colSupportOfRows (homotopyOp2D ...) (zeroRowsOfSet φ (flagInteriorOdd t₀ s))` equals
`flagInteriorOdd t₀ s` whenever `5 ≤ s` or the diagonal entry of `M` at `(0, t₀ + 1)` is
nonzero. -/
theorem colSupportOfRows_flagInteriorOdd_eq {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    (hsharp : 5 ≤ s ∨ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t
      (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) (⟨0, hm⟩, ⟨t₀ + 1, by omega⟩) ≠ 0) :
    colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
      (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) = flagInteriorOdd t₀ s :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).colSupportOfRows_flagInteriorOdd_eq
    hm ht₀ hs3 ht₀s hnm hodd hγ hsharp

/-- Unconditional column-support equality for `flagInteriorOdd t₀ s` for all odd `s ≥ 5`. -/
theorem colSupportOfRows_flagInteriorOdd_eq_of_five_le {m n : ℕ} (hm : 0 < m)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ)
    {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs5 : 5 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
      (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) = flagInteriorOdd t₀ s :=
  colSupportOfRows_flagInteriorOdd_eq hm hh₁ hh₂ v β hK lam ht φ hsol ht₀ (by omega) ht₀s hnm hodd
    hγ (Or.inl hs5)

/-- Explicit `6 × 6` normalized counterexample at `s = 3` (`t₀ = 1`, `t = 0`, `h₁ = h₂ = 1`,
`v = 0`, all off-diagonal entries of `K` strictly negative, and `K ∉ multipleEigenvalueSet2D`):
for every `β : ℝ`, `φ` solves `homotopy2D (stiffness2D 1 1 0) β 1 1 K φ 2 0 = 0`, has maximal
first-column zero interval `IsCol0ZeroInterval _ φ 1 3`, yet
`colSupportOfRows (homotopyOp2D ...) (zeroRowsOfSet φ (flagInteriorOdd 1 3)) =
flagInteriorOdd 1 3 \ {(0, 2)} ≠ flagInteriorOdd 1 3`. -/
theorem exists_counterexample_colSupportOfRows_flagInteriorOdd_three (β : ℝ) :
    ∃ (K : TridiagParam2D 6 6) (φ : Fin 6 × Fin 6 → ℝ),
      K ∉ multipleEigenvalueSet2D (stiffness2D 1 1 0) ∧
      (∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * 6 - 1), K (i, ⟨2 * j + 1, hj⟩) < 0) ∧
      homotopy2D (stiffness2D 1 1 0) β 1 1 K φ 2 0 = 0 ∧
      IsCol0ZeroInterval (by decide : 0 < 6) φ 1 3 ∧
      colSupportOfRows (homotopyOp2D (stiffness2D 1 1 0) K 2 0)
        (zeroRowsOfSet φ (flagInteriorOdd 1 3)) =
          flagInteriorOdd 1 3 \ {((0 : Fin 6), (2 : Fin 6))} ∧
      colSupportOfRows (homotopyOp2D (stiffness2D 1 1 0) K 2 0)
        (zeroRowsOfSet φ (flagInteriorOdd 1 3)) ≠ flagInteriorOdd 1 3 := by
  obtain ⟨h00, h01, h02, h03, h04⟩ := cexFlagOddVec_col0_props
  have hψ_dot_pos : 0 < dotProduct cexFlagOddVec cexFlagOddVec :=
    lt_of_lt_of_le (mul_pos h00 h00)
      (Finset.single_le_sum (fun q _ ↦ mul_self_nonneg (cexFlagOddVec q))
        (Finset.mem_univ ((0 : Fin 6), (0 : Fin 6))))
  let c : ℝ := 1 / Real.sqrt (dotProduct cexFlagOddVec cexFlagOddVec)
  have hc_ne : c ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr hψ_dot_pos)).ne'
  let φ : Fin 6 × Fin 6 → ℝ := c • cexFlagOddVec
  have hsol1 : (1 - (0 : ℝ)) • (randomBlockTridiag2D cexFlagOddParam *ᵥ φ) +
      stiffness2D 1 1 0 *ᵥ φ + ((0 : ℝ) * β) • vecCube φ - (2 : ℝ) • φ = 0 := by
    have h2 : (2 : ℝ) • φ = c • (2 : ℝ) • cexFlagOddVec := smul_comm 2 c cexFlagOddVec
    simp only [sub_zero, one_smul, zero_mul, zero_smul, add_zero, h2, φ, Matrix.mulVec_smul,
      ← smul_add, ← smul_sub, cexFlagOddVec_sol, smul_zero]
  have hhom : homotopy2D (stiffness2D 1 1 0) β 1 1 cexFlagOddParam φ 2 0 = 0 := by
    rw [homotopy2D_def, Prod.mk_eq_zero]; refine ⟨hsol1, ?_⟩
    have hdot : dotProduct φ φ = 1 := by
      simp only [φ, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : Real.sqrt (dotProduct cexFlagOddVec cexFlagOddVec) ^ 2 =
          dotProduct cexFlagOddVec cexFlagOddVec := Real.sq_sqrt hψ_dot_pos.le
      dsimp only [c]
      rw [← mul_assoc, div_mul_div_comm, one_mul, ← sq, hsq, one_div_mul_cancel hψ_dot_pos.ne']
    rw [hdot]; norm_num
  have hγ : IsCol0ZeroInterval (by decide : 0 < 6) φ 1 3 := by
    refine ⟨by decide, fun j hj h1 h2 ↦ ?_,
      fun _ _ ↦ by simpa [φ] using mul_ne_zero hc_ne h00.ne',
      fun _ ↦ by simpa [φ] using mul_ne_zero hc_ne h04⟩
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · simp [φ, h01]
    · simp [φ, h02]
    · simp [φ, h03]
  have hM := isStencilOp_homotopyOp2D (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)
    (0 : Fin 6 × Fin 6 → ℝ) β (fun i j hj ↦ (cexFlagOddParam_offDiag_neg i j hj).le) 2
    (by norm_num : (0 : ℝ) < 1) φ hsol1
  have hdiff := hM.colSupportOfRows_flagInteriorOdd_three_eq_diff_of_diag_zero
    (by decide : 0 < 6) (by decide : 0 < 1) (by decide : 1 + 3 < 6) le_rfl hγ cexFlagOdd_diag0
  refine ⟨cexFlagOddParam, φ, cexFlagOddParam_not_mem_multipleEigenvalueSet2D,
    cexFlagOddParam_offDiag_neg, hhom, hγ, hdiff, fun heq ↦ ?_⟩
  have hmem : ((0 : Fin 6), (2 : Fin 6)) ∈ (flagInteriorOdd 1 3 : Set (Fin 6 × Fin 6)) := by
    rw [mem_flagInteriorOdd_iff]; decide
  rw [← heq, hdiff] at hmem; exact hmem.2 rfl

/-- Disproof of the literal `s ≥ 3` Case-(4) column-support equality in `arXiv:2101.09043v1`: it
is not true that every interior odd flag of length `s ≥ 3` (even under `K ∉ U₁` and negative
off-diagonal entries) satisfies
`colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) = flagInteriorOdd t₀ s`. -/
theorem not_forall_colSupportOfRows_flagInteriorOdd_eq :
    ¬ ∀ (m n : ℕ) (hn6 : 6 ≤ n) (_hnm : n ≤ m) (h₁ h₂ β : ℝ), 0 < h₁ → 0 < h₂ → 0 < β →
      ∀ (v : Fin m × Fin n → ℝ), (∀ p, 0 ≤ v p) →
      ∀ (K : TridiagParam2D m n),
        K ∉ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) →
        (∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) < 0) →
      ∀ (φ : Fin m × Fin n → ℝ) (lam t : ℝ), t ∈ Set.Ico 0 1 →
        homotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ K φ lam t = 0 →
      ∀ (t₀ s : ℕ), 0 < t₀ → 3 ≤ s → t₀ + s < n → Odd s →
        IsCol0ZeroInterval (by omega) φ t₀ s →
        colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
          (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) = flagInteriorOdd t₀ s := by
  intro hall
  obtain ⟨K, φ, hK_mult, hK, hhom, hγ, _, hne⟩ :=
    exists_counterexample_colSupportOfRows_flagInteriorOdd_three 1
  exact hne (hall 6 6 le_rfl le_rfl 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0
    (fun _ ↦ le_rfl) K hK_mult hK φ 2 0 ⟨le_rfl, zero_lt_one⟩ hhom 1 3 zero_lt_one le_rfl
    (by decide) ⟨1, rfl⟩ hγ)

/-- **Lemma 3.14 (general stencil)**: Let `γ` be an interior zero-valued component of column `0` of
odd size `s ≥ 3` (`n ≤ m`), with flag `F_γ = flagInteriorOdd t₀ s`, tip `p_tip = flagTip t₀ s`, and
zero-row set `I₁ = zeroRowsOfSet φ F_γ`. If `I₂` is disjoint from `I₁`, `M(I₂, :)` is row full
rank, and `colSupportOfRows M I₁ ∩ colSupportOfRows M I₂ = {p_tip}`, then `M(I₁ ∪ I₂, :)` is row
full rank. -/
theorem IsStencilOp.linearIndependent_rows_flag_union {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n)
    (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    {I₂ : Set (Fin m × Fin n)}
    (hdisj : Disjoint (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) I₂)
    (hli₂ : LinearIndependent ℝ (fun r : I₂ ↦ M r.1))
    (hoverlap : colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) ∩
      colSupportOfRows M I₂ =
        {flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
          (by have := Nat.div_le_self (s - 1) 2; omega)}) :
    LinearIndependent ℝ
      (fun r : (zeroRowsOfSet φ (flagInteriorOdd t₀ s) ∪ I₂ : Set (Fin m × Fin n)) ↦ M r.1) := by
  classical
  have hdiv : (s - 1) / 2 ≤ s - 1 := Nat.div_le_self _ _
  let I₁ := zeroRowsOfSet φ (flagInteriorOdd t₀ s)
  let p_tip : Fin m × Fin n := flagTip t₀ s (by omega) (by omega)
  obtain ⟨hrow_iff, _⟩ := hM.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset
    hm ht₀ hs3 ht₀s hnm hodd hγ
  rw [Fintype.linearIndependent_iff]; intro c hsum
  have hI₁ : ∀ (d i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) (hp : (⟨i, hi⟩, ⟨j, hj⟩) ∈ I₁),
      j - (t₀ + i) = d → c ⟨(⟨i, hi⟩, ⟨j, hj⟩), Set.mem_union_left I₂ hp⟩ = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro i; induction i using Nat.strong_induction_on with
      | ind i ih_i =>
        intro hi j hj hp hd
        obtain ⟨hp1, hp2l, hp2u⟩ := (hrow_iff (⟨i, hi⟩, ⟨j, hj⟩)).mp hp; dsimp only at hp1 hp2l hp2u
        let p : Fin m × Fin n := (⟨i, hi⟩, ⟨j, hj⟩)
        let q : Fin m × Fin n := (⟨i, hi⟩, ⟨j - 1, by omega⟩)
        have hMpq_ne : M p q ≠ 0 :=
          (hM.adj_neg p q ((gridAdj_iff_cases p q).mpr
            (Or.inr ⟨rfl, Or.inr (by dsimp [p, q]; omega)⟩))).ne
        have hq_ne_tip : q ≠ p_tip := fun h ↦ by
          have := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h
          dsimp only [q, p_tip] at this; rw [flagTip_def] at this; dsimp only at this; omega
        have hq_not_I₂ : q ∉ colSupportOfRows M I₂ := fun hq2 ↦ hq_ne_tip <| by
          have hq1 : q ∈ colSupportOfRows M I₁ := ⟨p, hp, hMpq_ne⟩
          have hmem : q ∈ colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) ∩
            colSupportOfRows M I₂ := ⟨hq1, hq2⟩
          rw [hoverlap] at hmem; exact hmem
        have hcol := congrFun hsum q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single ⟨p, Set.mem_union_left I₂ hp⟩] at hcol
        · exact (mul_eq_zero.mp hcol).resolve_right hMpq_ne
        · intro r _ hreq; rcases r with ⟨⟨a, b⟩, hr⟩; rcases hr with hr1 | hr2
          · obtain ⟨ha1, hb2l, hb2u⟩ := (hrow_iff (a, b)).mp hr1; dsimp only at ha1 hb2l hb2u
            by_cases hM0 : M (a, b) q = 0
            · dsimp only; change c _ * M (a, b) q = 0; rw [hM0, mul_zero]
            · have hclose : Int.natAbs ((a.1 : ℤ) - i) + Int.natAbs ((b.1 : ℤ) - (j - 1)) ≤ 1 := by
                by_cases habq : (a, b) = q
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj habq; dsimp [q]; omega
                · have hadj : GridAdj (a, b) q := by_contra fun hn ↦
                    hM0 (hM.not_adj_zero (a, b) q habq hn)
                  rw [gridAdj_iff] at hadj; dsimp [q] at hadj; omega
              by_cases hd_lt : b.1 - (t₀ + a.1) < j - (t₀ + i)
              · rw [ih_d (b.1 - (t₀ + a.1)) (by omega) a.1 a.2 b.1 b.2 hr1 rfl, zero_mul]
              · by_cases ha_lt : a.1 < i
                · rw [ih_i a.1 ha_lt a.2 b.1 b.2 hr1 (by omega), zero_mul]
                · exact False.elim (hreq (Subtype.ext (Prod.ext
                    (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [p]; omega)))))
          · have hM0 : M (a, b) q = 0 := not_not.mp fun h ↦ hq_not_I₂ ⟨(a, b), hr2, h⟩
            dsimp only; change c _ * M (a, b) q = 0; rw [hM0, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hsum₂ : ∑ r : I₂, c ⟨r.1, Or.inr r.2⟩ • M r.1 = 0 := by
    ext k; have hk0 := congrFun hsum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk0 ⊢
    let e : (I₁ ∪ I₂ : Set (Fin m × Fin n)) ≃ I₁ ⊕ I₂ := Equiv.Set.union hdisj
    rw [← hk0, ← e.symm.sum_comp (fun r ↦ c r * M r.1 k), Fintype.sum_sum_type]
    have hzero₁ : (∑ r : I₁, c (e.symm (Sum.inl r)) * M (e.symm (Sum.inl r)).1 k) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        change c ⟨r.1, Set.mem_union_left I₂ r.2⟩ * M r.1 k = 0
        rw [hI₁ (r.1.2.1 - (t₀ + r.1.1.1)) r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2 r.2 rfl, zero_mul]
    rw [hzero₁, zero_add]; rfl
  have hc₂ := Fintype.linearIndependent_iff.mp hli₂ (fun r : I₂ ↦ c ⟨r.1, Or.inr r.2⟩) hsum₂
  intro ⟨x, hx⟩; rcases hx with hx1 | hx2
  · exact hI₁ (x.2.1 - (t₀ + x.1.1)) x.1.1 x.1.2 x.2.1 x.2.2 hx1 rfl
  · exact hc₂ ⟨x, hx2⟩

/-- **Lemma 3.14**: Let `γ` be an interior zero-valued component of column `0` of odd size `s ≥ 3`
(`n ≤ m`), with flag `F_γ = flagInteriorOdd t₀ s`, tip `p_tip = flagTip t₀ s`, and zero-row set
`I₁ = zeroRowsOfSet φ F_γ`. If `I₂` is disjoint from `I₁`, `M(I₂, :)` is row full rank, and
`colSupportOfRows M I₁ ∩ colSupportOfRows M I₂ = {p_tip}`, then `M(I₁ ∪ I₂, :)` is row full
rank. -/
theorem linearIndependent_rows_flag_union {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (ht₀ : 0 < t₀) (hs3 : 3 ≤ s) (ht₀s : t₀ + s < n) (hnm : n ≤ m)
    (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    {I₂ : Set (Fin m × Fin n)}
    (hdisj : Disjoint (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) I₂)
    (hli₂ : LinearIndependent ℝ
      (fun r : I₂ ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1))
    (hoverlap : colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
        (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) ∩
      colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t) I₂ =
        {flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
          (by have := Nat.div_le_self (s - 1) 2; omega)}) :
    LinearIndependent ℝ
      (fun r : (zeroRowsOfSet φ (flagInteriorOdd t₀ s) ∪ I₂ : Set (Fin m × Fin n)) ↦
        homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).linearIndependent_rows_flag_union
    hm ht₀ hs3 ht₀s hnm hodd hγ hdisj hli₂ hoverlap

/-- General stencil formulation of union row full rank for `flagOfInterval n t₀ s` and an external
zero-node set `G` (`Disjoint (flagOfInterval n t₀ s) G`), deducing `s < n`, `0 < t₀`,
`t₀ + s < n`, and `colSupportOfRows M I₁ ∩ colSupportOfRows M I₂ = {flagTip t₀ s}` directly from
`φ ≠ 0` and `(colSupportOfRows M I₁ ∩ colSupportOfRows M I₂).Nonempty`. -/
theorem IsStencilOp.linearIndependent_rows_flagOfInterval_union {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (hφne : φ ≠ 0)
    {t₀ s : ℕ} (hs2 : 2 < s) (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    {G : Set (Fin m × Fin n)} (hdisjG : Disjoint (flagOfInterval n t₀ s : Set (Fin m × Fin n)) G)
    (hli₂ : LinearIndependent ℝ (fun r : zeroRowsOfSet φ G ↦ M r.1))
    (hne_inter : (colSupportOfRows M (zeroRowsOfSet φ (flagOfInterval n t₀ s)) ∩
      colSupportOfRows M (zeroRowsOfSet φ G)).Nonempty) :
    LinearIndependent ℝ
      (fun r : (zeroRowsOfSet φ (flagOfInterval n t₀ s) ∪ zeroRowsOfSet φ G :
          Set (Fin m × Fin n)) ↦ M r.1) := by
  have hsn : s < n := hM.col0_zero_interval_lt_n hm hφne hγ
  have hsupp₁ := hM.colSupportOfRows_flagOfInterval_subset hm (by omega) hsn hnm hγ
  obtain ⟨k₀, hk₀1, p'₀, hp'₀, hMk₀⟩ := hne_inter
  have hp'₀_mem := (mem_zeroRowsOfSet_iff φ G p'₀).mp hp'₀
  have hp'₀_not : p'₀ ∉ flagOfInterval n t₀ s :=
    fun hpF ↦ Set.disjoint_left.mp hdisjG hpF hp'₀_mem.1
  obtain ⟨ht₀, ht₀s, _, hs3, hk₀_tip⟩ := hM.external_zero_neighbor_of_flagOfInterval hm
    (by omega) hsn hnm hγ hp'₀_mem.2.1 hp'₀_not (hsupp₁ hk₀1) hMk₀
  have hflag_eq : (flagOfInterval n t₀ s : Set (Fin m × Fin n)) = flagInteriorOdd t₀ s := by
    rw [flagOfInterval_def]; simp only [show t₀ ≠ 0 by omega, show t₀ + s ≠ n by omega,
      Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
  have hdisj : Disjoint (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) (zeroRowsOfSet φ G) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rw [← hflag_eq] at hp1; exact Set.disjoint_left.mp hdisjG hp1.1 hp2.1
  have hoverlap :
      colSupportOfRows M (zeroRowsOfSet φ (flagInteriorOdd t₀ s)) ∩
        colSupportOfRows M (zeroRowsOfSet φ G) =
          {flagTip t₀ s (by have := Nat.div_le_self (s - 1) 2; omega)
            (by have := Nat.div_le_self (s - 1) 2; omega)} := by
    rw [← hflag_eq]
    refine Subset.antisymm (fun q ⟨hq1, p', hp', hMpq⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr (hk₀_tip ▸ ⟨hk₀1, p'₀, hp'₀, hMk₀⟩))
    have hp'_mem := (mem_zeroRowsOfSet_iff φ G p').mp hp'
    obtain ⟨_, _, _, _, hq_tip⟩ := hM.external_zero_neighbor_of_flagOfInterval hm (by omega) hsn
      hnm hγ hp'_mem.2.1 (fun hpF ↦ Set.disjoint_left.mp hdisjG hpF hp'_mem.1) (hsupp₁ hq1) hMpq
    exact Set.mem_singleton_iff.mpr hq_tip
  rw [hflag_eq]
  exact hM.linearIndependent_rows_flag_union hm ht₀ hs3 ht₀s hnm hodd hγ hdisj hli₂ hoverlap

/-- Union row full rank for `flagOfInterval n t₀ s` and an external zero-node set `G` under
`homotopyOp2D`, deducing `0 < t₀` and `t₀ + s < n` directly from nonempty column-support
overlap. -/
theorem linearIndependent_rows_flagOfInterval_union {m n : ℕ} (hm : 0 < m)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (v : Fin m × Fin n → ℝ) (β : ℝ)
    {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0) (lam : ℝ)
    {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ) (hφne : φ ≠ 0)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (hs2 : 2 < s) (hnm : n ≤ m) (hodd : Odd s) (hγ : IsCol0ZeroInterval hm φ t₀ s)
    {G : Set (Fin m × Fin n)} (hdisjG : Disjoint (flagOfInterval n t₀ s : Set (Fin m × Fin n)) G)
    (hli₂ : LinearIndependent ℝ
      (fun r : zeroRowsOfSet φ G ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1))
    (hne_inter : (colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
        (zeroRowsOfSet φ (flagOfInterval n t₀ s)) ∩
      colSupportOfRows (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
        (zeroRowsOfSet φ G)).Nonempty) :
    LinearIndependent ℝ
      (fun r : (zeroRowsOfSet φ (flagOfInterval n t₀ s) ∪ zeroRowsOfSet φ G :
          Set (Fin m × Fin n)) ↦
        homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) := by
  have hM := isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol
  exact hM.linearIndependent_rows_flagOfInterval_union hm hφne hs2 hnm hodd hγ hdisjG hli₂ hne_inter

end Papers.arxiv_2101_09043
