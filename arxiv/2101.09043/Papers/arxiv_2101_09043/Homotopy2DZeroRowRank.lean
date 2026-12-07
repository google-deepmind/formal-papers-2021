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

public import Papers.arxiv_2101_09043.Homotopy2DFlagRank

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Row Full Rank and Bordered Surjectivity for 2D Stencil Operators

This module establishes the general five-point stencil row-full-rank theorem on the zero-row index
set `R⁰ = zeroRowSet (paramJac2D φ)`, the bordered linear-map surjectivity helpers used in
Theorem 3.15 and Section 3.2.2, and the spectral construction of singular zero-row parameter
witnesses outside the positive orthant for Xuping Zhang and Haimei Huo, *Homotopy Methods for
Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.09043».IsStencilOp.linearIndependent_zeroRows`: for `6 ≤ n ≤ m` and any
  five-point stencil operator `M` along a nonzero grid vector `φ ≠ 0`, the rows of `M` indexed by
  `zeroRowSet (paramJac2D φ)` are linearly independent.
* `Papers.«arxiv-2101.09043».surjective_dotProduct_rows_of_linearIndependent`,
  `Papers.«arxiv-2101.09043».surjective_bordered_zeroRows`: dual surjectivity of linearly
  independent row evaluation and its `-φ`-bordered extension when `M *ᵥ φ` vanishes on `R⁰`.
* `Papers.«arxiv-2101.09043».exists_cex_col0_dependent_tridiagParam2D`: constructs `K` outside the
  multiple-eigenvalue locus and outside the positive orthant, together with a normalized homotopy
  zero `(φ, 0, t)` on `t ∈ [0, 1)`, such that the `j = 0` rows of `homotopyOp2D` lie in `R⁰` and
  sum to zero.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Theorem 3.15 proof (`nonlinear_eigenvalue_problem.tex:1199-1277`, Step 1 row full rank of
    `M(R⁰, :)`, Step 2 bordered Jacobian surjectivity, and positive-orthant counterexample):
    `IsStencilOp.linearIndependent_zeroRows`, `surjective_dotProduct_rows_of_linearIndependent`,
    `surjective_bordered_zeroRows`, `exists_cex_col0_dependent_tridiagParam2D`

## Formalization notes

See `Homotopy2DFlagRank.lean`, `Homotopy2DRegularity.lean`, and `README.md#formalization-notes` for
the Lemma 3.12(v) and Theorem 3.15 / Section 3.2.2 formalization notes
(`exists_cex_col0_dependent_tridiagParam2D`).
-/

public section

open Function Matrix Module Set
open scoped BigOperators

namespace Papers.arxiv_2101_09043

private lemma exists_maximal_col0_zero_interval {m n : ℕ} (hm : 0 < m) (φ : Fin m × Fin n → ℝ)
    (j₀ : Fin n) (hφ0 : φ (⟨0, hm⟩, j₀) = 0) :
    ∃ t₀ s : ℕ, IsCol0ZeroInterval hm φ t₀ s ∧ t₀ ≤ j₀.1 ∧ j₀.1 < t₀ + s := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦
    a ≤ j₀ ∧ ∀ k : Fin n, a ≤ k → k ≤ j₀ → φ (⟨0, hm⟩, k) = 0
  let R : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦
    j₀ ≤ b ∧ ∀ k : Fin n, j₀ ≤ k → k ≤ b → φ (⟨0, hm⟩, k) = 0
  have hLne : L.Nonempty := ⟨j₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun k h1 h2 ↦ (le_antisymm h2 h1) ▸ hφ0⟩⟩
  have hRne : R.Nonempty := ⟨j₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun k h1 h2 ↦ (le_antisymm h2 h1) ▸ hφ0⟩⟩
  let a := L.min' hLne; let b := R.max' hRne
  have ha := Finset.mem_filter.mp (L.min'_mem hLne)
  have hb := Finset.mem_filter.mp (R.max'_mem hRne)
  have hprev : ∀ (ha0 : 0 < a.1), φ (⟨0, hm⟩, ⟨a.1 - 1, by omega⟩) ≠ 0 := fun ha0 h0 ↦ by
    have hmem : (⟨a.1 - 1, by omega⟩ : Fin n) ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; have := ha.2.1; omega), fun k hk1 hk2 ↦ ?_⟩
    · have := L.min'_le _ hmem; rw [Fin.le_def] at this; dsimp [a] at this; omega
    · by_cases hka : a ≤ k; · exact ha.2.2 k hka hk2
      · have hk_eq : k = ⟨a.1 - 1, by omega⟩ :=
          Fin.ext (by rw [Fin.le_def] at hk1 hka; dsimp at *; omega)
        rw [hk_eq]; exact h0
  have hnext : ∀ (hb1 : b.1 + 1 < n), φ (⟨0, hm⟩, ⟨b.1 + 1, hb1⟩) ≠ 0 := fun hb1 h0 ↦ by
    have hmem : (⟨b.1 + 1, hb1⟩ : Fin n) ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; have := hb.2.1; omega), fun k hk1 hk2 ↦ ?_⟩
    · have := R.le_max' _ hmem; rw [Fin.le_def] at this; dsimp [b] at this; omega
    · by_cases hkb : k ≤ b; · exact hb.2.2 k hk1 hkb
      · have hk_eq : k = ⟨b.1 + 1, hb1⟩ :=
          Fin.ext (by rw [Fin.le_def] at hk2 hkb; dsimp at *; omega)
        rw [hk_eq]; exact h0
  have ha_le : a.1 ≤ j₀.1 := ha.2.1
  have hb_le : j₀.1 ≤ b.1 := hb.2.1
  refine ⟨a.1, b.1 + 1 - a.1, ⟨by have := b.isLt; omega, fun j hj h1 h2 ↦ ?_,
    fun ha0 _ ↦ hprev ha0, fun hb1 ↦ ?_⟩, ha_le, by omega⟩
  · by_cases hj_le : (⟨j, hj⟩ : Fin n) ≤ j₀
    · exact ha.2.2 ⟨j, hj⟩ (Fin.le_def.mpr h1) hj_le
    · exact hb.2.2 ⟨j, hj⟩ (le_of_not_ge hj_le) (Fin.le_def.mpr (by dsimp; omega))
  · have hidx : (⟨a.1 + (b.1 + 1 - a.1), hb1⟩ : Fin n) = ⟨b.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; exact hnext (by omega)

private lemma isCol0ZeroInterval_eq_or_disjoint {m n : ℕ} {hm : 0 < m} {φ : Fin m × Fin n → ℝ}
    {t₁ s₁ t₂ s₂ : ℕ} (h1 : IsCol0ZeroInterval hm φ t₁ s₁) (h2 : IsCol0ZeroInterval hm φ t₂ s₂)
    (hs1 : 0 < s₁) (hs2 : 0 < s₂) :
    (t₁ = t₂ ∧ s₁ = s₂) ∨ t₁ + s₁ ≤ t₂ ∨ t₂ + s₂ ≤ t₁ := by
  by_cases hdisj : t₁ + s₁ ≤ t₂ ∨ t₂ + s₂ ≤ t₁; · exact Or.inr hdisj
  · left
    have ht_eq : t₁ = t₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2.2.2.1 (by omega) (by have := h2.1; omega)
          (h1.2.1 (t₂ - 1) (by have := h2.1; omega) (by omega) (by omega))
      · exact h1.2.2.1 (by omega) (by have := h1.1; omega)
          (h2.2.1 (t₁ - 1) (by have := h1.1; omega) (by omega) (by omega))
    subst ht_eq; refine ⟨rfl, ?_⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2.2.2 (by have := h2.1; omega)
        (h2.2.1 (t₁ + s₁) (by have := h2.1; omega) (by omega) (by omega))
    · exact h2.2.2.2 (by have := h1.1; omega)
        (h1.2.1 (t₁ + s₂) (by have := h1.1; omega) (by omega) (by omega))

/-- For `6 ≤ n ≤ m` and any five-point stencil operator `M` along a nonzero grid vector `φ ≠ 0`,
the rows of `M` indexed by `zeroRowSet (paramJac2D φ)` are linearly independent. -/
theorem IsStencilOp.linearIndependent_zeroRows {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (hφne : φ ≠ 0) :
    LinearIndependent ℝ (fun r : zeroRowSet (paramJac2D φ) ↦ M r.1) := by
  classical
  have hm : 0 < m := by omega
  let ℐ : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      fun γ ↦ IsCol0ZeroInterval hm φ γ.1 γ.2 ∧ 2 ≤ γ.2
  have hℐ_mem : ∀ {t₀ s : ℕ}, IsCol0ZeroInterval hm φ t₀ s → 2 ≤ s → (t₀, s) ∈ ℐ := by
    intro t₀ s hγ hs2
    have hle := hγ.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hγ, hs2⟩
  have hℐ_spec : ∀ γ ∈ ℐ,
      IsCol0ZeroInterval hm φ γ.1 γ.2 ∧ 2 ≤ γ.2 ∧ γ.2 < n ∧
      colSupportOfRows M (zeroRowsOfSet φ (flagOfInterval n γ.1 γ.2)) ⊆
        flagOfInterval n γ.1 γ.2 ∧
      LinearIndependent ℝ (fun r : zeroRowsOfSet φ (flagOfInterval n γ.1 γ.2) ↦ M r.1) := by
    intro γ hγ
    obtain ⟨hcol, hs2⟩ := (Finset.mem_filter.mp hγ).2
    have hsn : γ.2 < n := hM.col0_zero_interval_lt_n hm hφne hcol
    have hsubO : (flagOfInterval n γ.1 γ.2 : Set (Fin m × Fin n)) ⊆ rowsExceptLastCol m n :=
      flagOfInterval_subset_rowsExceptLastCol hsn hnm
    refine ⟨hcol, hs2, hsn,
      hM.colSupportOfRows_flagOfInterval_subset hm hs2 hsn hnm hcol,
      hM.linearIndependent_rows_subset_Om (fun p hp ↦ hsubO hp.1)⟩
  have hℐ_disj : ∀ {γ₁ γ₂ : ℕ × ℕ}, γ₁ ∈ ℐ → γ₂ ∈ ℐ → γ₁ ≠ γ₂ →
      Disjoint (flagOfInterval n γ₁.1 γ₁.2 : Set (Fin m × Fin n))
        (flagOfInterval n γ₂.1 γ₂.2) := by
    intro γ₁ γ₂ h1 h2 hne
    obtain ⟨hcol1, hs1, _, _, _⟩ := hℐ_spec γ₁ h1
    obtain ⟨hcol2, hs2, _, _, _⟩ := hℐ_spec γ₂ h2
    rcases isCol0ZeroInterval_eq_or_disjoint hcol1 hcol2 (by omega) (by omega) with ⟨ht, hs⟩ | hdisj
    · exact False.elim (hne (Prod.ext ht hs))
    · exact disjoint_flagOfInterval hdisj
  let rowFlag (γ : ℕ × ℕ) : Set (Fin m × Fin n) :=
    zeroRowsOfSet φ (flagOfInterval n γ.1 γ.2)
  let R_flags : Set (Fin m × Fin n) := ⋃ γ ∈ ℐ, rowFlag γ
  let R_bar : Set (Fin m × Fin n) := zeroRowSet (paramJac2D φ) \ R_flags
  have hR_bar_O1 : R_bar ⊆ rowsExceptFirstCol m n := by
    rintro p ⟨hp0, hpnot⟩
    rw [mem_rowsExceptFirstCol_iff]
    by_contra hp1_0
    have hp1 : p.1 = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
    have hnot : p ∉ nonzeroRowSet (paramJac2D φ) := by
      rw [← compl_zeroRowSet_eq_nonzeroRowSet, Set.mem_compl_iff, not_not]; exact hp0
    rw [mem_nonzeroRowSet_paramJac2D_iff] at hnot; push Not at hnot
    obtain ⟨hφp, hup, hdn⟩ := hnot
    have hφ0 : φ (⟨0, hm⟩, p.2) = 0 := by rwa [← hp1]
    obtain ⟨t₀, s, hγ, ht₀_le, hp2_lt⟩ := exists_maximal_col0_zero_interval hm φ p.2 hφ0
    have hs2 : 2 ≤ s := by
      by_cases hp2_pos : 0 < p.2.1
      · have hdn0 : φ (⟨0, hm⟩, ⟨p.2.1 - 1, by omega⟩) = 0 := by
          have := hdn hp2_pos; rwa [hp1] at this
        by_contra hs_lt; have ht₀_eq : t₀ = p.2.1 := by omega
        exact hγ.2.2.1 (by omega) (by omega) (by convert hdn0 using 2; ext <;> simp; omega)
      · have hp2_add : p.2.1 + 1 < n := by omega
        have hup0 : φ (⟨0, hm⟩, ⟨p.2.1 + 1, hp2_add⟩) = 0 := by
          have := hup hp2_add; rwa [hp1] at this
        by_contra hs_lt; have hts_eq : t₀ + s = p.2.1 + 1 := by omega
        exact hγ.2.2.2 (by omega) (by convert hup0 using 2; ext <;> simp; omega)
    have hγ_mem : (t₀, s) ∈ ℐ := hℐ_mem hγ hs2
    have hp_in_flag : p ∈ (flagOfInterval n t₀ s : Set (Fin m × Fin n)) := by
      rw [flagOfInterval_def]; split_ifs <;>
        simp only [mem_flagBottomCorner_iff, mem_flagTopCorner_iff, mem_flagInteriorEven_iff,
          mem_flagInteriorOdd_iff] <;> omega
    exact hpnot (Set.mem_iUnion.mpr ⟨(t₀, s), Set.mem_iUnion.mpr ⟨hγ_mem, ⟨hp_in_flag, hp0⟩⟩⟩)
  let isOddInt (γ : ℕ × ℕ) : Prop :=
    0 < γ.1 ∧ γ.1 + γ.2 < n ∧ Odd γ.2
  let ℐ_A : Finset (ℕ × ℕ) := ℐ.filter (fun γ ↦ ¬ isOddInt γ)
  let ℐ_B : Finset (ℕ × ℕ) := ℐ.filter isOddInt
  let I₀ : Set (Fin m × Fin n) := R_bar ∪ ⋃ γ ∈ ℐ_A, rowFlag γ
  have hli_I₀ : LinearIndependent ℝ (fun r : I₀ ↦ M r.1) := by
    let bFin : Fin ℐ_A.card ≃ {γ // γ ∈ ℐ_A} := ℐ_A.equivFin.symm
    let blocks : Fin (ℐ_A.card + 1) → Set I₀ :=
      Fin.cases {r : I₀ | r.1 ∈ R_bar} (fun k ↦ {r : I₀ | r.1 ∈ rowFlag (bFin k).1})
    have hU : (⋃ k : Fin (ℐ_A.card + 1), blocks k) = Set.univ := by
      ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases r.2 with hr_bar | hr_A
      · exact ⟨0, hr_bar⟩
      · simp only [Set.mem_iUnion, exists_prop] at hr_A
        obtain ⟨γ, hγA, hrγ⟩ := hr_A
        refine ⟨(bFin.symm ⟨γ, hγA⟩).succ, ?_⟩
        simpa only [blocks, Fin.cases_succ, Equiv.apply_symm_apply, Set.mem_ofPred_eq] using hrγ
    refine linearIndependent_rows_of_disjoint_colSupport
      (fun (r : I₀) (q : Fin m × Fin n) ↦ M r.1 q) blocks ?_ hU ?_ ?_
    · intro i j hne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (hne rfl)
        | succ k =>
          rw [Set.disjoint_left]; intro r hr1 hr2
          exact hr1.2 (Set.mem_iUnion.mpr ⟨(bFin k).1,
            Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp (bFin k).2).1, hr2⟩⟩)
      | succ k₁ =>
        cases j using Fin.cases with
        | zero =>
          rw [Set.disjoint_left]; intro r hr1 hr2
          exact hr2.2 (Set.mem_iUnion.mpr ⟨(bFin k₁).1,
            Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp (bFin k₁).2).1, hr1⟩⟩)
        | succ k₂ =>
          have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg Fin.succ h)
          have hγ_ne : (bFin k₁).1 ≠ (bFin k₂).1 :=
            fun h ↦ hk_ne (bFin.injective (Subtype.ext h))
          rw [Set.disjoint_left]; intro r hr1 hr2
          exact Set.disjoint_left.mp
            (hℐ_disj (Finset.mem_filter.mp (bFin k₁).2).1
              (Finset.mem_filter.mp (bFin k₂).2).1 hγ_ne) hr1.1 hr2.1
    · intro i
      cases i using Fin.cases with
      | zero =>
        exact (hM.linearIndependent_rows_subset_O1 hR_bar_O1).comp
          (fun r : blocks 0 ↦ (⟨r.1.1, r.2⟩ : R_bar))
          (fun r₁ r₂ h ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : R_bar → Fin m × Fin n) h)))
      | succ k =>
        exact (hℐ_spec (bFin k).1 (Finset.mem_filter.mp (bFin k).2).1).2.2.2.2.comp
          (fun r : blocks k.succ ↦ (⟨r.1.1, r.2⟩ : rowFlag (bFin k).1))
          (fun r₁ r₂ h ↦ Subtype.ext
            (Subtype.ext (congrArg (Subtype.val : rowFlag (bFin k).1 → Fin m × Fin n) h)))
    · have hdisj_0_succ : ∀ k : Fin ℐ_A.card,
          Disjoint {q : Fin m × Fin n | ∃ r ∈ blocks 0, M r.1 q ≠ 0}
            {q : Fin m × Fin n | ∃ r ∈ blocks k.succ, M r.1 q ≠ 0} := by
        intro k
        obtain ⟨hγ₁_mem, hnot_odd⟩ := Finset.mem_filter.mp (bFin k).2
        obtain ⟨hcol₁, hs2₁, hsn₁, hsupp₁, _⟩ := hℐ_spec (bFin k).1 hγ₁_mem
        rw [Set.disjoint_left]; intro q ⟨r, hr_bar, hMpq⟩ ⟨r₂, hr₂, hMr₂q⟩
        have hqF : q ∈ flagOfInterval n (bFin k).1.1 (bFin k).1.2 := hsupp₁ ⟨r₂.1, hr₂, hMr₂q⟩
        have hp_zero : φ r.1 = 0 := by
          have hp_not : r.1 ∉ nonzeroRowSet (paramJac2D φ) := by
            rw [← compl_zeroRowSet_eq_nonzeroRowSet, Set.mem_compl_iff, not_not]; exact hr_bar.1
          rw [mem_nonzeroRowSet_paramJac2D_iff] at hp_not; push Not at hp_not; exact hp_not.1
        have hp_notF : r.1 ∉ flagOfInterval n (bFin k).1.1 (bFin k).1.2 := fun hpF ↦
          hr_bar.2 (Set.mem_iUnion.mpr ⟨(bFin k).1,
            Set.mem_iUnion.mpr ⟨hγ₁_mem, ⟨hpF, hr_bar.1⟩⟩⟩)
        obtain ⟨ht₀, ht₀s, hodd, _, _⟩ := hM.external_zero_neighbor_of_flagOfInterval
          hm hs2₁ hsn₁ hnm hcol₁ hp_zero hp_notF hqF hMpq
        exact hnot_odd ⟨ht₀, ht₀s, hodd⟩
      intro i j hne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (hne rfl)
        | succ k => exact hdisj_0_succ k
      | succ k₁ =>
        cases j using Fin.cases with
        | zero => exact (hdisj_0_succ k₁).symm
        | succ k₂ =>
          have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg Fin.succ h)
          have hγ_ne : (bFin k₁).1 ≠ (bFin k₂).1 :=
            fun h ↦ hk_ne (bFin.injective (Subtype.ext h))
          obtain ⟨_, _, _, hsupp₁, _⟩ := hℐ_spec (bFin k₁).1 (Finset.mem_filter.mp (bFin k₁).2).1
          obtain ⟨_, _, _, hsupp₂, _⟩ := hℐ_spec (bFin k₂).1 (Finset.mem_filter.mp (bFin k₂).2).1
          rw [Set.disjoint_left]; intro q ⟨r₁, hr₁, hMr₁q⟩ ⟨r₂, hr₂, hMr₂q⟩
          exact Set.disjoint_left.mp
            (hℐ_disj (Finset.mem_filter.mp (bFin k₁).2).1
              (Finset.mem_filter.mp (bFin k₂).2).1 hγ_ne)
            (hsupp₁ ⟨r₁.1, hr₁, hMr₁q⟩) (hsupp₂ ⟨r₂.1, hr₂, hMr₂q⟩)
  have hli_ind : ∀ S : Finset (ℕ × ℕ), S ⊆ ℐ_B →
      LinearIndependent ℝ (fun r : (I₀ ∪ ⋃ γ ∈ S, rowFlag γ : Set (Fin m × Fin n)) ↦ M r.1) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _; have heq : (I₀ ∪ ⋃ γ ∈ (∅ : Finset (ℕ × ℕ)), rowFlag γ) = I₀ := by simp
      rw [heq]; exact hli_I₀
    | @insert γ S hγS ih =>
      intro hsub
      have hγ_B : γ ∈ ℐ_B := hsub (Finset.mem_insert_self γ S)
      have hS_B : S ⊆ ℐ_B := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨hγ_mem, ht₀, ht₀s, hodd⟩ := Finset.mem_filter.mp hγ_B
      obtain ⟨hcol, hs2, hsn, hsupp, _⟩ := hℐ_spec γ hγ_mem
      have hs3 : 3 ≤ γ.2 := by obtain ⟨k, hk⟩ := hodd; omega
      have hflag_eq :
          flagOfInterval n γ.1 γ.2 = (flagInteriorOdd γ.1 γ.2 : Set (Fin m × Fin n)) := by
        rw [flagOfInterval_def]
        simp only [show γ.1 ≠ 0 by omega, show γ.1 + γ.2 ≠ n by omega,
          Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
      let I₁ : Set (Fin m × Fin n) := zeroRowsOfSet φ (flagInteriorOdd γ.1 γ.2)
      let I₂ : Set (Fin m × Fin n) := I₀ ∪ ⋃ γ' ∈ S, rowFlag γ'
      have hset_eq : (I₀ ∪ ⋃ γ' ∈ insert γ S, rowFlag γ') = I₁ ∪ I₂ := by
        ext p
        simp only [I₁, I₂, rowFlag, Finset.mem_insert, Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (h | ⟨i, rfl | hiS, hp⟩)
          · exact Or.inr (Or.inl h)
          · left; rwa [← hflag_eq]
          · exact Or.inr (Or.inr ⟨i, hiS, hp⟩)
        · rintro (hp | h | ⟨i, hiS, hp⟩)
          · right; refine ⟨γ, Or.inl rfl, ?_⟩; rwa [hflag_eq]
          · exact Or.inl h
          · right; exact ⟨i, Or.inr hiS, hp⟩
      rw [hset_eq]
      have hdisj_I₁_I₂ : Disjoint I₁ I₂ := by
        rw [Set.disjoint_left]; intro p hp1 hp2
        have hp1' : p ∈ rowFlag γ := by dsimp only [rowFlag]; rwa [hflag_eq]
        dsimp only [I₂, I₀] at hp2
        rcases hp2 with (hp_bar | hp_A) | hp_S
        · exact hp_bar.2 (Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨hγ_mem, hp1'⟩⟩)
        · simp only [Set.mem_iUnion, exists_prop] at hp_A
          obtain ⟨γ', hγ'A, hpγ'⟩ := hp_A
          have hne : γ ≠ γ' := fun h ↦
            (Finset.mem_filter.mp hγ'A).2 (h ▸ ⟨ht₀, ht₀s, hodd⟩)
          exact Set.disjoint_left.mp
            (hℐ_disj hγ_mem (Finset.mem_filter.mp hγ'A).1 hne) hp1'.1 hpγ'.1
        · simp only [Set.mem_iUnion, exists_prop] at hp_S
          obtain ⟨γ', hγ'S, hpγ'⟩ := hp_S
          have hne : γ ≠ γ' := fun h ↦ hγS (h ▸ hγ'S)
          exact Set.disjoint_left.mp
            (hℐ_disj hγ_mem (Finset.mem_filter.mp (hS_B hγ'S)).1 hne) hp1'.1 hpγ'.1
      have hI₂_sub : I₂ ⊆ zeroRowSet (paramJac2D φ) := by
        intro p hp2
        dsimp only [I₂, I₀] at hp2
        rcases hp2 with (hp_bar | hp_A) | hp_S
        · exact hp_bar.1
        · simp only [Set.mem_iUnion, exists_prop] at hp_A
          obtain ⟨_, _, hpγ'⟩ := hp_A; exact hpγ'.2
        · simp only [Set.mem_iUnion, exists_prop] at hp_S
          obtain ⟨_, _, hpγ'⟩ := hp_S; exact hpγ'.2
      have hdiv : (γ.2 - 1) / 2 ≤ γ.2 - 1 := Nat.div_le_self _ _
      let p_tip : Fin m × Fin n := flagTip γ.1 γ.2 (by omega) (by omega)
      have hinter_sub : colSupportOfRows M I₁ ∩ colSupportOfRows M I₂ ⊆ {p_tip} := by
        rintro q ⟨hq1, p', hp'2, hMpq⟩
        have hqF : q ∈ flagOfInterval n γ.1 γ.2 := by
          apply hsupp; dsimp only [I₁] at hq1; rwa [hflag_eq]
        have hp'_zero : φ p' = 0 := by
          have hp'_not : p' ∉ nonzeroRowSet (paramJac2D φ) := by
            rw [← compl_zeroRowSet_eq_nonzeroRowSet, Set.mem_compl_iff, not_not]; exact hI₂_sub hp'2
          rw [mem_nonzeroRowSet_paramJac2D_iff] at hp'_not; push Not at hp'_not; exact hp'_not.1
        have hp'_notF : p' ∉ flagOfInterval n γ.1 γ.2 := fun hp'F ↦
          Set.disjoint_left.mp hdisj_I₁_I₂ ⟨by rwa [← hflag_eq], hI₂_sub hp'2⟩ hp'2
        obtain ⟨_, _, _, _, hq_tip⟩ :=
          hM.external_zero_neighbor_of_flagOfInterval hm hs2 hsn hnm hcol hp'_zero hp'_notF hqF hMpq
        exact Set.mem_singleton_iff.mpr hq_tip
      by_cases htip_mem : p_tip ∈ colSupportOfRows M I₂
      · have htip_mem1 : p_tip ∈ colSupportOfRows M I₁ := by
          obtain ⟨k, hk⟩ := hodd
          let p_prev : Fin m × Fin n := (⟨k - 1, by omega⟩, ⟨γ.1 + k, by omega⟩)
          have hp_prev_mem : p_prev ∈ I₁ :=
            ((hM.zeroRowsOfSet_flagInteriorOdd_iff_and_colSupport_subset
              hm ht₀ hs3 ht₀s hnm ⟨k, hk⟩ hcol).1 p_prev).mpr (by dsimp [p_prev]; omega)
          have hadj_tip : GridAdj p_prev p_tip :=
            (gridAdj_iff_cases p_prev p_tip).mpr
              (Or.inl ⟨by ext; dsimp [p_prev, p_tip]; rw [flagTip_def]; dsimp; omega,
                by left; dsimp [p_prev, p_tip]; rw [flagTip_def]; dsimp; omega⟩)
          exact ⟨p_prev, hp_prev_mem, (hM.adj_neg p_prev p_tip hadj_tip).ne⟩
        have hoverlap : colSupportOfRows M I₁ ∩ colSupportOfRows M I₂ = {p_tip} :=
          Subset.antisymm hinter_sub (Set.singleton_subset_iff.mpr ⟨htip_mem1, htip_mem⟩)
        exact hM.linearIndependent_rows_flag_union hm ht₀ hs3 ht₀s hnm hodd hcol
          hdisj_I₁_I₂ (ih hS_B) hoverlap
      · have hdisj_supp : Disjoint (colSupportOfRows M I₁) (colSupportOfRows M I₂) :=
          Set.disjoint_left.mpr fun q hq1 hq2 ↦
            htip_mem ((Set.mem_singleton_iff.mp (hinter_sub ⟨hq1, hq2⟩)) ▸ hq2)
        let U12 := (I₁ ∪ I₂ : Set (Fin m × Fin n))
        let b2 : Fin 2 → Set U12 :=
          fun b ↦ if b = 0 then {r : U12 | r.1 ∈ I₂} else {r : U12 | r.1 ∈ I₁}
        have hcov12 : (⋃ b : Fin 2, b2 b) = Set.univ := by
          ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases r.2 with hr1 | hr2
          · exact ⟨1, by simp [b2, hr1]⟩
          · exact ⟨0, by simp [b2, hr2]⟩
        refine linearIndependent_rows_of_disjoint_colSupport
          (fun (r : U12) (q : Fin m × Fin n) ↦ M r.1 q) b2 ?_ hcov12 ?_ ?_
        · intro b₁ b₂' hne; fin_cases b₁ <;> fin_cases b₂'
          · exact False.elim (hne rfl)
          · simp only [b2]
            exact Set.disjoint_left.mpr fun r hr2 hr1 ↦ Set.disjoint_left.mp hdisj_I₁_I₂ hr1 hr2
          · simp only [b2]
            exact Set.disjoint_left.mpr fun r hr1 hr2 ↦ Set.disjoint_left.mp hdisj_I₁_I₂ hr1 hr2
          · exact False.elim (hne rfl)
        · intro b; fin_cases b
          · have hb0 : ∀ r : b2 0, r.1.1 ∈ I₂ := fun r ↦ by
              have hr := r.2; simp only [b2, ↓reduceIte, Set.mem_ofPred_eq] at hr; exact hr
            exact (ih hS_B).comp (fun r : b2 0 ↦ (⟨r.1.1, hb0 r⟩ : I₂))
              (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          · have hb1 : ∀ r : b2 1, r.1.1 ∈ I₁ := fun r ↦ by
              have hr := r.2
              simp only [b2, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq] at hr; exact hr
            have hsubO : I₁ ⊆ rowsExceptLastCol m n := by
              dsimp only [I₁]; rw [← hflag_eq]
              exact fun p hp ↦ flagOfInterval_subset_rowsExceptLastCol hsn hnm hp.1
            exact (hM.linearIndependent_rows_subset_Om hsubO).comp
              (fun r : b2 1 ↦ (⟨r.1.1, hb1 r⟩ : I₁))
              (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
        · intro b₁ b₂' hne; fin_cases b₁ <;> fin_cases b₂'
          · exact False.elim (hne rfl)
          · simp only [b2]; rw [Set.disjoint_left]; intro q ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
            exact Set.disjoint_left.mp hdisj_supp ⟨r₂.1, hr₂, h2⟩ ⟨r₁.1, hr₁, h1⟩
          · simp only [b2]; rw [Set.disjoint_left]; intro q ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
            exact Set.disjoint_left.mp hdisj_supp ⟨r₁.1, hr₁, h1⟩ ⟨r₂.1, hr₂, h2⟩
          · exact False.elim (hne rfl)
  have hall_eq : (I₀ ∪ ⋃ γ ∈ ℐ_B, rowFlag γ) = zeroRowSet (paramJac2D φ) := by
    ext p; constructor
    · intro hp; dsimp only [I₀] at hp
      rcases hp with (hp_bar | hp_A) | hp_B
      · exact hp_bar.1
      · simp only [Set.mem_iUnion, exists_prop] at hp_A; obtain ⟨_, _, hpγ⟩ := hp_A; exact hpγ.2
      · simp only [Set.mem_iUnion, exists_prop] at hp_B; obtain ⟨_, _, hpγ⟩ := hp_B; exact hpγ.2
    · intro hp0
      by_cases hp_flag : p ∈ R_flags
      · simp only [R_flags, Set.mem_iUnion, exists_prop] at hp_flag
        obtain ⟨γ, hγ, hpγ⟩ := hp_flag
        by_cases hodd : isOddInt γ
        · exact Or.inr (Set.mem_iUnion.mpr ⟨γ,
            Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hγ, hodd⟩, hpγ⟩⟩)
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨γ,
            Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hγ, hodd⟩, hpγ⟩⟩))
      · exact Or.inl (Or.inl ⟨hp0, hp_flag⟩)
  have hfinal := hli_ind ℐ_B Subset.rfl
  rwa [hall_eq] at hfinal

/-- Linearly independent rows of a finite matrix define a surjective row-evaluation map. -/
theorem surjective_dotProduct_rows_of_linearIndependent {α β : Type*}
    [Finite α] [Fintype β]
    (v : α → (β → ℝ)) (hli : LinearIndependent ℝ v) :
    Function.Surjective (fun u : β → ℝ ↦ fun i : α ↦ dotProduct (v i) u) := by
  classical
  cases nonempty_fintype α
  let L : (α → ℝ) →ₗ[ℝ] (β → ℝ) := Fintype.linearCombination ℝ v
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro g hg; ext i; exact Fintype.linearIndependent_iff.mp hli g hg i
  have hdual := LinearMap.dualMap_surjective_iff.mpr hLinj
  intro y
  let ψ : Module.Dual ℝ (α → ℝ) :=
    { toFun := fun c ↦ dotProduct c y, map_add' := fun c₁ c₂ ↦ add_dotProduct c₁ c₂ y,
      map_smul' := fun r c ↦ by simp [smul_dotProduct] }
  obtain ⟨Φ, hΦ⟩ := hdual ψ
  refine ⟨fun j ↦ Φ (Pi.single j 1), funext fun i ↦ ?_⟩
  have hi : Φ (L (Pi.single i 1)) = ψ (Pi.single i 1) := congrFun (congrArg DFunLike.coe hΦ) _
  have hLi : L (Pi.single i 1) = v i := by simp [L, Fintype.linearCombination_apply]
  have hψi : ψ (Pi.single i 1) = y i := by simp [ψ]
  rw [hLi, hψi] at hi
  dsimp only [dotProduct]
  rw [← hi]
  have hv_eq : v i = ∑ j : β, v i j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Bordered row surjectivity: if the rows of `M` on `R` are linearly independent, `(M *ᵥ φ) r = 0`
for all `r ∈ R`, and `φ ⬝ᵥ φ ≠ 0`, then `u ↦ ((M *ᵥ u)|_R, -φ ⬝ᵥ u)` is surjective. -/
theorem surjective_bordered_zeroRows {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    {R : Set (Fin m × Fin n)} (hli : LinearIndependent ℝ (fun r : R ↦ M r.1))
    (hMφ : ∀ r ∈ R, (M *ᵥ φ) r = 0) (hφ_norm : dotProduct φ φ ≠ 0) :
    Function.Surjective
      (fun u : Fin m × Fin n → ℝ ↦ (fun r : R ↦ (M *ᵥ u) r.1, -dotProduct φ u)) := by
  classical
  let v : R ⊕ Unit → (Fin m × Fin n → ℝ) := Sum.elim (fun r : R ↦ M r.1) (fun _ ↦ -φ)
  have hli_ext : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have hdot : dotProduct (∑ s : R ⊕ Unit, c s • v s) φ = 0 := by rw [hsum, zero_dotProduct]
    rw [Fintype.sum_sum_type, add_dotProduct] at hdot
    have h1 : dotProduct (∑ r : R, c (Sum.inl r) • v (Sum.inl r)) φ = 0 := by
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [smul_dotProduct, smul_eq_mul,
          show dotProduct (v (Sum.inl r)) φ = (M *ᵥ φ) r.1 from rfl, hMφ r.1 r.2, mul_zero]
    rw [h1, zero_add, Fintype.sum_unique, PUnit.default_eq_unit] at hdot
    have h2 : dotProduct (c (Sum.inr ()) • v (Sum.inr ())) φ =
        c (Sum.inr ()) * -dotProduct φ φ := by simp [v, smul_dotProduct, neg_dotProduct]
    rw [h2] at hdot
    have hc_inr : c (Sum.inr ()) = 0 := by
      rcases mul_eq_zero.mp hdot with h | h
      · exact h
      · exact absurd (neg_eq_zero.mp h) hφ_norm
    have hsum_inl : ∑ r : R, c (Sum.inl r) • M r.1 = 0 := by
      simpa [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, v, hc_inr] using hsum
    have hc_inl := Fintype.linearIndependent_iff.mp hli (fun r ↦ c (Sum.inl r)) hsum_inl
    rintro (r | ⟨⟩); exacts [hc_inl r, hc_inr]
  intro ⟨w, r⟩
  obtain ⟨u, hu⟩ := surjective_dotProduct_rows_of_linearIndependent v hli_ext
    (Sum.elim w (fun _ ↦ r))
  refine ⟨u, Prod.ext (funext fun i ↦ ?_) ?_⟩
  · simpa [v, mulVec] using congrFun hu (Sum.inl i)
  · simpa [v, neg_dotProduct] using congrFun hu (Sum.inr ())

private lemma sum_two_fin {n : ℕ} (f : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b) (ca cb : ℝ) :
    (∑ s : Fin n, f s * (if s = a then ca else if s = b then cb else 0)) = f a * ca + f b * cb := by
  have hpt : ∀ s : Fin n, f s * (if s = a then ca else if s = b then cb else 0) =
      (if s = a then f s * ca else 0) + (if s = b then f s * cb else 0) := fun s ↦ by
    by_cases hsa : s = a
    · subst hsa; simp [hab]
    · by_cases hsb : s = b <;> simp [hsa, hsb, hab.symm]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private noncomputable def cexP1 (n : ℕ) (u w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s k ↦
    if k.1 = 0 then (if s.1 = 0 then 1 else if s.1 = 1 then u else 0)
    else if k.1 = 1 then (if s.1 = 0 then -u else if s.1 = 1 then 1 else 0)
    else if k.1 = n - 2 then (if s.1 = n - 2 then w else if s.1 = n - 1 then 1 else 0)
    else if k.1 = n - 1 then (if s.1 = n - 2 then -1 else if s.1 = n - 1 then w else 0)
    else if s = k then 1 else 0

private noncomputable def cexQ1Entry (n : ℕ) (u w : ℝ) (j s : ℕ) : ℝ :=
  if j = 0 then (if s = 0 then (1 + u ^ 2)⁻¹ else if s = 1 then u * (1 + u ^ 2)⁻¹ else 0)
  else if j = 1 then (if s = 0 then -u * (1 + u ^ 2)⁻¹ else if s = 1 then (1 + u ^ 2)⁻¹ else 0)
  else if j = n - 2 then
    (if s = n - 2 then w * (1 + w ^ 2)⁻¹ else if s = n - 1 then (1 + w ^ 2)⁻¹ else 0)
  else if j = n - 1 then
    (if s = n - 2 then -(1 + w ^ 2)⁻¹ else if s = n - 1 then w * (1 + w ^ 2)⁻¹ else 0)
  else if j = s then 1 else 0

private noncomputable def cexQ1 (n : ℕ) (u w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j s ↦ cexQ1Entry n u w j.1 s.1

private lemma mul_cexP1_apply {n : ℕ} (hn6 : 6 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (u w : ℝ)
    (j k : Fin n) :
    (M * cexP1 n u w) j k =
      if k.1 = 0 then M j ⟨0, by omega⟩ + M j ⟨1, by omega⟩ * u
      else if k.1 = 1 then -(M j ⟨0, by omega⟩ * u) + M j ⟨1, by omega⟩
      else if k.1 = n - 2 then M j ⟨n - 2, by omega⟩ * w + M j ⟨n - 1, by omega⟩
      else if k.1 = n - 1 then -M j ⟨n - 2, by omega⟩ + M j ⟨n - 1, by omega⟩ * w
      else M j k := by
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let jn2 : Fin n := ⟨n - 2, by omega⟩
  let jn1 : Fin n := ⟨n - 1, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hn21 : jn2 ≠ jn1 := by simp [jn2, jn1, Fin.ext_iff]; omega
  have hs0 : ∀ s : Fin n, (s.1 = 0) ↔ s = j0 := fun s ↦ (@Fin.ext_iff n s j0).symm
  have hs1 : ∀ s : Fin n, (s.1 = 1) ↔ s = j1 := fun s ↦ (@Fin.ext_iff n s j1).symm
  have hsn2 : ∀ s : Fin n, (s.1 = n - 2) ↔ s = jn2 := fun s ↦ (@Fin.ext_iff n s jn2).symm
  have hsn1 : ∀ s : Fin n, (s.1 = n - 1) ↔ s = jn1 := fun s ↦ (@Fin.ext_iff n s jn1).symm
  rw [Matrix.mul_apply]; dsimp only [cexP1, Matrix.of_apply]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, hs0, hs1]; rw [sum_two_fin (M j) j0 j1 h01]; ring
  · by_cases hk1 : k.1 = 1
    · simp only [hk1, Nat.one_ne_zero, ↓reduceIte, hs0, hs1]
      rw [sum_two_fin (M j) j0 j1 h01]; ring
    · by_cases hkn2 : k.1 = n - 2
      · simp only [hkn2, show ¬ n - 2 = 0 by omega, show ¬ n - 2 = 1 by omega, ↓reduceIte,
          hsn2, hsn1]
        rw [sum_two_fin (M j) jn2 jn1 hn21]; ring
      · by_cases hkn1 : k.1 = n - 1
        · simp only [hkn1, show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega,
            show ¬ n - 1 = n - 2 by omega, ↓reduceIte, hsn2, hsn1]
          rw [sum_two_fin (M j) jn2 jn1 hn21]; ring
        · simp [hk0, hk1, hkn2, hkn1, Finset.sum_ite_eq']

private lemma cexQ1_mul_cexP1 {n : ℕ} (hn6 : 6 ≤ n) (u w : ℝ) :
    cexQ1 n u w * cexP1 n u w = 1 := by
  have hu2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hw2 : 1 + w ^ 2 ≠ 0 := by positivity
  ext j k; rw [mul_cexP1_apply hn6, Matrix.one_apply]
  simp only [Fin.ext_iff]
  dsimp only [cexQ1, Matrix.of_apply]
  by_cases hj0 : j.1 = 0
  · simp only [cexQ1Entry, hj0, Nat.one_ne_zero, ↓reduceIte,
      show ¬ n - 2 = 0 by omega, show ¬ n - 2 = 1 by omega,
      show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega]
    split_ifs <;> try omega
    (all_goals field_simp [hu2]); all_goals ring
  · by_cases hj1 : j.1 = 1
    · simp only [cexQ1Entry, hj1, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega,
        show ¬ n - 2 = 0 by omega, show ¬ n - 2 = 1 by omega,
        show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega]
      split_ifs <;> try omega
      (all_goals field_simp [hu2]); all_goals ring
    · by_cases hjn2 : j.1 = n - 2
      · simp only [cexQ1Entry, hjn2, ↓reduceIte, show ¬ n - 2 = 0 by omega,
          show ¬ n - 2 = 1 by omega, show ¬ n - 1 = n - 2 by omega]
        split_ifs <;> try omega
        (all_goals field_simp [hw2]); all_goals ring
      · by_cases hjn1 : j.1 = n - 1
        · simp only [cexQ1Entry, hjn1, ↓reduceIte, show ¬ n - 1 = 0 by omega,
            show ¬ n - 1 = 1 by omega, show ¬ n - 1 = n - 2 by omega]
          split_ifs <;> try omega
          (all_goals field_simp [hw2]); all_goals ring
        · simp only [cexQ1Entry, hj0, hj1, hjn2, hjn1, ↓reduceIte]
          split_ifs <;> try omega
          all_goals ring

private noncomputable def cexBlockParam1D {n : ℕ} (a b u w r : ℝ) (mid1 : Fin n → ℝ) :
    Fin (2 * n - 1) → ℝ := fun c ↦
  if c.1 = 0 then a
  else if c.1 = 1 then r
  else if c.1 = 2 then a + r * (u - u⁻¹)
  else if c.1 = 2 * (n - 2) then b + r * (w - w⁻¹)
  else if c.1 = 2 * (n - 2) + 1 then r
  else if c.1 = 2 * (n - 1) then b
  else if c.1 % 2 = 0 then mid1 ⟨c.1 / 2, by omega⟩
  else 0

private lemma cexBlockParam1D_zero {n : ℕ} (a b u w r : ℝ) (mid1 : Fin n → ℝ) (h : 0 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨0, h⟩ = a := rfl

private lemma cexBlockParam1D_one {n : ℕ} (a b u w r : ℝ) (mid1 : Fin n → ℝ) (h : 1 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨1, h⟩ = r := rfl

private lemma cexBlockParam1D_two {n : ℕ} (a b u w r : ℝ) (mid1 : Fin n → ℝ) (h : 2 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2, h⟩ = a + r * (u - u⁻¹) := rfl

private lemma cexBlockParam1D_n2 {n : ℕ} (hn6 : 6 ≤ n) (a b u w r : ℝ) (mid1 : Fin n → ℝ)
    (h : 2 * (n - 2) < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2 * (n - 2), h⟩ = b + r * (w - w⁻¹) := by
  simp only [cexBlockParam1D, show ¬ 2 * (n - 2) = 0 by omega, show ¬ 2 * (n - 2) = 1 by omega,
    show ¬ 2 * (n - 2) = 2 by omega, ↓reduceIte]

private lemma cexBlockParam1D_n2_odd {n : ℕ} (hn6 : 6 ≤ n) (a b u w r : ℝ) (mid1 : Fin n → ℝ)
    (h : 2 * (n - 2) + 1 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2 * (n - 2) + 1, h⟩ = r := by
  simp only [cexBlockParam1D, show ¬ 2 * (n - 2) + 1 = 0 by omega,
    show ¬ 2 * (n - 2) + 1 = 1 by omega, show ¬ 2 * (n - 2) + 1 = 2 by omega,
    show ¬ 2 * (n - 2) + 1 = 2 * (n - 2) by omega, ↓reduceIte]

private lemma cexBlockParam1D_n1 {n : ℕ} (hn6 : 6 ≤ n) (a b u w r : ℝ) (mid1 : Fin n → ℝ)
    (h : 2 * (n - 1) < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2 * (n - 1), h⟩ = b := by
  simp only [cexBlockParam1D, show ¬ 2 * (n - 1) = 0 by omega, show ¬ 2 * (n - 1) = 1 by omega,
    show ¬ 2 * (n - 1) = 2 by omega, show ¬ 2 * (n - 1) = 2 * (n - 2) by omega,
    show ¬ 2 * (n - 1) = 2 * (n - 2) + 1 by omega, ↓reduceIte]

private lemma cexBlockParam1D_mid {n : ℕ} (hn6 : 6 ≤ n) (a b u w r : ℝ) (mid1 : Fin n → ℝ)
    (k : Fin n) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ n - 3) (h : 2 * k.1 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2 * k.1, h⟩ = mid1 k := by
  simp only [cexBlockParam1D, show ¬ 2 * k.1 = 0 by omega, show ¬ 2 * k.1 = 1 by omega,
    show ¬ 2 * k.1 = 2 by omega, show ¬ 2 * k.1 = 2 * (n - 2) by omega,
    show ¬ 2 * k.1 = 2 * (n - 2) + 1 by omega, show ¬ 2 * k.1 = 2 * (n - 1) by omega,
    show (2 * k.1) % 2 = 0 by omega, ↓reduceIte]
  congr 1; ext; dsimp; omega

private lemma cexBlockParam1D_odd_zero {n : ℕ} (hn6 : 6 ≤ n) (a b u w r : ℝ) (mid1 : Fin n → ℝ)
    (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≠ n - 2) (h : 2 * m + 1 < 2 * n - 1) :
    cexBlockParam1D a b u w r mid1 ⟨2 * m + 1, h⟩ = 0 := by
  simp only [cexBlockParam1D, show ¬ 2 * m + 1 = 0 by omega, show ¬ 2 * m + 1 = 1 by omega,
    show ¬ 2 * m + 1 = 2 by omega, show ¬ 2 * m + 1 = 2 * (n - 2) by omega,
    show ¬ 2 * m + 1 = 2 * (n - 2) + 1 by omega, show ¬ 2 * m + 1 = 2 * (n - 1) by omega,
    show ¬ (2 * m + 1) % 2 = 0 by omega, ↓reduceIte]

private noncomputable def cexBlockEig1D (n : ℕ) (a b u w r : ℝ)
    (mid1 : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.1 = 0 then a + r * u
  else if k.1 = 1 then a - r / u
  else if k.1 = n - 2 then b + r * w
  else if k.1 = n - 1 then b - r / w
  else mid1 k

private lemma tridiagBlock1D_cex_mul_cexP1 {n : ℕ} (hn6 : 6 ≤ n) {a b u w r : ℝ}
    (hu : u ≠ 0) (hw : w ≠ 0) (mid1 : Fin n → ℝ) :
    tridiagBlock1D (cexBlockParam1D a b u w r mid1) * cexP1 n u w =
      cexP1 n u w * Matrix.diagonal (cexBlockEig1D n a b u w r mid1) := by
  let κ := cexBlockParam1D a b u w r mid1
  have hcol0 : ∀ j : Fin n, tridiagBlock1D κ j ⟨0, by omega⟩ =
      if j.1 = 0 then a else if j.1 = 1 then r else 0 := fun j ↦ by
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ 2 ≤ j.1 by omega) with hj | hj | hj
    · have h0_lt : 0 < n := by omega
      rw [show j = ⟨0, h0_lt⟩ from Fin.ext hj, tridiagBlock1D_diag]; rfl
    · rw [tridiagBlock1D_subdiag _ _ _ (by dsimp; omega)]
      simp only [hj, Nat.one_ne_zero, ↓reduceIte]; rfl
    · rw [tridiagBlock1D_of_ne _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
  have hcol1 : ∀ j : Fin n, tridiagBlock1D κ j ⟨1, by omega⟩ =
      if j.1 = 0 then r else if j.1 = 1 then a + r * (u - u⁻¹) else 0 := fun j ↦ by
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ 3 ≤ j.1 by omega) with hj | hj | hj | hj
    · rw [tridiagBlock1D_superdiag _ _ _ (by dsimp; omega)]
      simp only [hj, ↓reduceIte]
      convert cexBlockParam1D_one a b u w r mid1 (by omega) using 2
    · have h1_lt : 1 < n := by omega
      rw [show j = ⟨1, h1_lt⟩ from Fin.ext hj, tridiagBlock1D_diag]
      simp only [Nat.one_ne_zero, ↓reduceIte]; rfl
    · rw [tridiagBlock1D_subdiag _ _ _ (by dsimp; omega)]
      simp only [hj, show ¬ (2 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
      exact cexBlockParam1D_odd_zero hn6 a b u w r mid1 1 le_rfl (by omega) _
    · rw [tridiagBlock1D_of_ne _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
  have hcoln2 : ∀ j : Fin n, tridiagBlock1D κ j ⟨n - 2, by omega⟩ =
      if j.1 = n - 2 then b + r * (w - w⁻¹) else if j.1 = n - 1 then r else 0 := fun j ↦ by
    rcases (show j.1 = n - 2 ∨ j.1 = n - 1 ∨ j.1 = n - 3 ∨ j.1 + 4 ≤ n by omega) with
        hj | hj | hj | hj
    · have hn2_lt : n - 2 < n := by omega
      rw [show j = ⟨n - 2, hn2_lt⟩ from Fin.ext hj, tridiagBlock1D_diag]
      simp only [↓reduceIte]; exact cexBlockParam1D_n2 hn6 a b u w r mid1 _
    · rw [tridiagBlock1D_subdiag _ _ _ (by dsimp; omega)]
      simp only [hj, show ¬ n - 1 = n - 2 by omega, ↓reduceIte]
      exact cexBlockParam1D_n2_odd hn6 a b u w r mid1 _
    · rw [tridiagBlock1D_superdiag _ _ _ (by dsimp; omega)]
      simp only [hj, show ¬ n - 3 = n - 2 by omega, show ¬ n - 3 = n - 1 by omega, ↓reduceIte]
      exact cexBlockParam1D_odd_zero hn6 a b u w r mid1 (n - 3) (by omega) (by omega) _
    · rw [tridiagBlock1D_of_ne _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp [show j.1 ≠ n - 2 by omega, show j.1 ≠ n - 1 by omega]
  have hcoln1 : ∀ j : Fin n, tridiagBlock1D κ j ⟨n - 1, by omega⟩ =
      if j.1 = n - 2 then r else if j.1 = n - 1 then b else 0 := fun j ↦ by
    rcases (show j.1 = n - 2 ∨ j.1 = n - 1 ∨ j.1 + 3 ≤ n by omega) with hj | hj | hj
    · rw [tridiagBlock1D_superdiag _ _ _ (by dsimp; omega)]
      simp only [hj, ↓reduceIte]
      exact cexBlockParam1D_n2_odd hn6 a b u w r mid1 _
    · have hn1_lt : n - 1 < n := by omega
      rw [show j = ⟨n - 1, hn1_lt⟩ from Fin.ext hj, tridiagBlock1D_diag]
      simp only [show ¬ n - 1 = n - 2 by omega, ↓reduceIte]
      exact cexBlockParam1D_n1 hn6 a b u w r mid1 _
    · rw [tridiagBlock1D_of_ne _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp [show j.1 ≠ n - 2 by omega, show j.1 ≠ n - 1 by omega]
  have hcolMid : ∀ (j k : Fin n), 2 ≤ k.1 → k.1 ≤ n - 3 →
      tridiagBlock1D κ j k = if j = k then mid1 k else 0 := fun j k hk1 hk2 ↦ by
    by_cases hjk : j = k
    · subst hjk; rw [tridiagBlock1D_diag]
      simp only [↓reduceIte]; exact cexBlockParam1D_mid hn6 a b u w r mid1 j hk1 hk2 _
    · simp only [hjk, ↓reduceIte]
      have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      by_cases hsup : j.1 + 1 = k.1
      · rw [tridiagBlock1D_superdiag _ _ _ hsup]
        exact cexBlockParam1D_odd_zero hn6 a b u w r mid1 j.1 (by omega) (by omega) _
      · by_cases hsub : k.1 + 1 = j.1
        · rw [tridiagBlock1D_subdiag _ _ _ hsub]
          exact cexBlockParam1D_odd_zero hn6 a b u w r mid1 k.1 (by omega) (by omega) _
        · exact tridiagBlock1D_of_ne _ _ _ hne hsup hsub
  ext j k
  rw [mul_cexP1_apply hn6, Matrix.mul_diagonal]
  dsimp only [cexP1, cexBlockEig1D, Matrix.of_apply]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte]; rw [hcol0, hcol1]
    split_ifs
    · ring
    · field_simp [hu]; ring
    · ring
  · by_cases hk1 : k.1 = 1
    · simp only [hk1, Nat.one_ne_zero, ↓reduceIte]; rw [hcol0, hcol1]
      split_ifs; all_goals (field_simp [hu]; ring)
    · by_cases hkn2 : k.1 = n - 2
      · simp only [hkn2, show ¬ n - 2 = 0 by omega, show ¬ n - 2 = 1 by omega, ↓reduceIte]
        rw [hcoln2, hcoln1]
        split_ifs; all_goals (field_simp [hw]; ring)
      · by_cases hkn1 : k.1 = n - 1
        · simp only [hkn1, show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega,
            show ¬ n - 1 = n - 2 by omega, ↓reduceIte]
          rw [hcoln2, hcoln1]
          split_ifs; all_goals (field_simp [hw]; ring)
        · have hk_mid : 2 ≤ k.1 ∧ k.1 ≤ n - 3 := by omega
          simp only [hk0, hk1, hkn2, hkn1, ↓reduceIte]; rw [hcolMid j k hk_mid.1 hk_mid.2]
          split_ifs <;> ring

private def blockDiag2D {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

private lemma blockDiag2D_mul {m n : ℕ} (B₁ B₂ : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    blockDiag2D B₁ * blockDiag2D B₂ = blockDiag2D (fun i ↦ B₁ i * B₂ i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, blockDiag2D, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte]
    have hpt : ∀ i : Fin m, (∑ s : Fin n, (if i₁ = i then B₁ i₁ j₁ s else 0) *
        (if i = i₁ then B₂ i s j₂ else 0)) =
        if i = i₁ then ∑ s : Fin n, B₁ i₁ j₁ s * B₂ i₁ s j₂ else 0 := fun i ↦ by
      by_cases hii : i = i₁
      · subst hii; simp
      · have hne : i₁ ≠ i := Ne.symm hii; simp [hii, hne]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : i₁ = i
    · subst h1; simp [hi]
    · simp [h1]

private noncomputable def cexNormConst2D (m : ℕ) (h₁ h₂ : ℝ) : ℝ :=
  1 / Real.sqrt ((m : ℝ) * h₁ * h₂)

private noncomputable def cexState2D (m n : ℕ) (h₁ h₂ : ℝ) : Fin m × Fin n → ℝ :=
  fun p ↦ if p.2.1 = n - 1 then cexNormConst2D m h₁ h₂ else 0

private lemma notMem_multipleEigenvalueSet2D_of_hasSimpleEigenvalues {m n : ℕ}
    {D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {K : TridiagParam2D m n}
    (h : HasSimpleEigenvalues (randomBlockTridiag2D K + D)) :
    K ∉ multipleEigenvalueSet2D D :=
  fun hm ↦ hm h

private lemma exists_cex_simpleEigenvalues_param1D {m n : ℕ} (hn6 : 6 ≤ n) (hnm : n ≤ m)
    (α γ : Fin m → ℝ) {r : ℝ} (hr_pos : 0 < r)
    (B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ∃ (u₁ u₂ : Fin m → ℝ) (mid : Fin m × Fin n → ℝ) (S : ℝ),
      1 < S ∧ HasSimpleEigenvalues
        (S • randomBlockTridiag2D (fun ⟨i, c_idx⟩ ↦
          cexBlockParam1D (α i) (γ i) (u₁ i) (u₂ i) r (fun j ↦ mid (i, j)) c_idx) + B) := by
  classical
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hn2_lt : n - 2 < n := by omega
  have hn1_lt : n - 1 < n := by omega
  let a : Fin m ⊕ Fin m → ℝ := Sum.elim α γ
  let idx : Fin m ⊕ Fin m → ℕ := Sum.elim (fun k ↦ k.1) (fun k ↦ m + k.1)
  have hidx_inj : Function.Injective idx := by
    rintro (k₁ | k₁) (k₂ | k₂) h <;> dsimp [idx] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let M₀ : ℝ := 1 + ∑ x : Fin m ⊕ Fin m, |a x|
  have ha_lt_M₀ : ∀ x, |a x| < M₀ := fun x ↦ by
    have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg (a y)) (Finset.mem_univ x)
    dsimp [M₀]; linarith
  have hM₀_pos : 0 < M₀ := lt_of_le_of_lt (abs_nonneg (a (Sum.inl ⟨0, hm⟩))) (ha_lt_M₀ _)
  let G : ℝ := 1 + ∑ x : Fin m ⊕ Fin m, ∑ y : Fin m ⊕ Fin m,
    if a x = a y then (0 : ℝ) else 1 / |a x - a y|
  have hG_bound : ∀ {x y}, a x ≠ a y → 1 / |a x - a y| < G := fun {x y} hne ↦ by
    have h1 : (if a x = a y then (0 : ℝ) else 1 / |a x - a y|) ≤
        ∑ y' : Fin m ⊕ Fin m, if a x = a y' then (0 : ℝ) else 1 / |a x - a y'| :=
      Finset.single_le_sum (f := fun y' ↦ if a x = a y' then (0 : ℝ) else 1 / |a x - a y'|)
        (fun y' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y)
    have h2 : (∑ y' : Fin m ⊕ Fin m, if a x = a y' then (0 : ℝ) else 1 / |a x - a y'|) ≤
        ∑ x' : Fin m ⊕ Fin m, ∑ y' : Fin m ⊕ Fin m,
          if a x' = a y' then (0 : ℝ) else 1 / |a x' - a y'| :=
      Finset.single_le_sum
        (f := fun x' ↦ ∑ y' : Fin m ⊕ Fin m, if a x' = a y' then (0 : ℝ) else 1 / |a x' - a y'|)
        (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ x)
    simp only [hne, ↓reduceIte] at h1; dsimp [G]; linarith
  have hG_pos : 0 < G := by
    dsimp [G]
    have : 0 ≤ ∑ x : Fin m ⊕ Fin m, ∑ y : Fin m ⊕ Fin m,
        if a x = a y then (0 : ℝ) else 1 / |a x - a y| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith
  let L : ℝ := 4 * r * G + (2 * M₀ + 1) / r + 1
  have hL_gt1 : 1 < L := by
    dsimp [L]
    have : 0 < 4 * r * G := by positivity
    have : 0 < (2 * M₀ + 1) / r := by positivity
    linarith
  let uOf (x : Fin m ⊕ Fin m) : ℝ := L * ((idx x + 1 : ℕ) : ℝ)
  have huOf_pos : ∀ x, 0 < uOf x := fun x ↦ by
    have : (0 : ℝ) < (idx x + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    dsimp [uOf]; nlinarith
  let mid : Fin m × Fin n → ℝ := fun p ↦ -(M₀ + r + 1 + ((gridEquiv m n p).1 : ℝ))
  let K₁ : TridiagParam2D m n := fun ⟨i, c_idx⟩ ↦
    cexBlockParam1D (α i) (γ i) (uOf (Sum.inl i)) (uOf (Sum.inr i)) r (fun j ↦ mid (i, j)) c_idx
  let A₁ := randomBlockTridiag2D K₁
  let P := blockDiag2D fun i ↦ cexP1 n (uOf (Sum.inl i)) (uOf (Sum.inr i))
  let Q := blockDiag2D fun i ↦ cexQ1 n (uOf (Sum.inl i)) (uOf (Sum.inr i))
  let d : Fin m × Fin n → ℝ := fun ⟨i, j⟩ ↦
    cexBlockEig1D n (α i) (γ i) (uOf (Sum.inl i)) (uOf (Sum.inr i)) r (fun k ↦ mid (i, k)) j
  have hQP : Q * P = 1 := by
    rw [blockDiag2D_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [blockDiag2D, Matrix.of_apply, cexQ1_mul_cexP1 hn6, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> simp [hi]
  have hconj : Q * A₁ * P = Matrix.diagonal d := by
    have hA₁_eq : A₁ = blockDiag2D fun i ↦ tridiagBlock1D (fun c_idx ↦ K₁ (i, c_idx)) := rfl
    have hAP : A₁ * P = P * Matrix.diagonal d := by
      have hdiag : Matrix.diagonal d =
          blockDiag2D fun i ↦ Matrix.diagonal (fun j ↦ d (i, j)) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.diagonal_apply, blockDiag2D, Matrix.of_apply, Prod.mk.injEq]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      rw [hA₁_eq, hdiag, blockDiag2D_mul, blockDiag2D_mul]
      congr 1; ext i : 1
      exact tridiagBlock1D_cex_mul_cexP1 hn6 (huOf_pos _).ne' (huOf_pos _).ne' _
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hrL : 2 * M₀ + 1 < r * L := by
    have h1 : 0 < 4 * r * G := by positivity
    have h2 : (2 * M₀ + 1) / r < L := by dsimp [L]; linarith
    have h3 := (div_lt_iff₀ hr_pos).mp h2
    linarith
  have hd_inj : Function.Injective d := by
    have hcat : ∀ p : Fin m × Fin n,
        ((p.2 = ⟨0, hn⟩ ∨ p.2 = ⟨n - 2, hn2_lt⟩) ∧ M₀ < d p) ∨
        ((p.2 = ⟨1, h1_lt⟩ ∨ p.2 = ⟨n - 1, hn1_lt⟩) ∧ -M₀ - r < d p ∧ d p < M₀) ∨
        (2 ≤ p.2.1 ∧ p.2.1 ≤ n - 3 ∧ d p < -M₀ - r) := fun ⟨i, j⟩ ↦ by
      by_cases hj0 : j = ⟨0, hn⟩
      · left; refine ⟨Or.inl hj0, ?_⟩
        subst hj0; simp only [d, cexBlockEig1D, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ ((idx (Sum.inl i) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        have h2 : r * L ≤ r * uOf (Sum.inl i) := by dsimp [uOf]; nlinarith
        have h3 := (abs_lt.mp (ha_lt_M₀ (Sum.inl i))).1; dsimp [a] at h3; linarith
      · by_cases hj1 : j = ⟨1, h1_lt⟩
        · right; left; refine ⟨Or.inl hj1, ?_⟩
          subst hj1; simp only [d, cexBlockEig1D, ↓reduceIte, Nat.one_ne_zero]
          have hu1 : 1 ≤ uOf (Sum.inl i) := by
            dsimp [uOf]
            have : (1 : ℝ) ≤ ((idx (Sum.inl i) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            nlinarith
          have hdiv_pos : 0 < r / uOf (Sum.inl i) := div_pos hr_pos (huOf_pos _)
          have hdiv_le : r / uOf (Sum.inl i) ≤ r := div_le_self hr_pos.le hu1
          have h3 := abs_lt.mp (ha_lt_M₀ (Sum.inl i)); dsimp [a] at h3
          exact ⟨by linarith, by linarith⟩
        · by_cases hjn2 : j = ⟨n - 2, hn2_lt⟩
          · left; refine ⟨Or.inr hjn2, ?_⟩
            subst hjn2
            simp only [d, cexBlockEig1D, ↓reduceIte, show ¬ n - 2 = 0 by omega,
              show ¬ n - 2 = 1 by omega]
            have h1 : (1 : ℝ) ≤ ((idx (Sum.inr i) + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos _
            have h2 : r * L ≤ r * uOf (Sum.inr i) := by dsimp [uOf]; nlinarith
            have h3 := (abs_lt.mp (ha_lt_M₀ (Sum.inr i))).1; dsimp [a] at h3; linarith
          · by_cases hjn1 : j = ⟨n - 1, hn1_lt⟩
            · right; left; refine ⟨Or.inr hjn1, ?_⟩
              subst hjn1
              simp only [d, cexBlockEig1D, ↓reduceIte, show ¬ n - 1 = 0 by omega,
                show ¬ n - 1 = 1 by omega, show ¬ n - 1 = n - 2 by omega]
              have hu1 : 1 ≤ uOf (Sum.inr i) := by
                dsimp [uOf]
                have : (1 : ℝ) ≤ ((idx (Sum.inr i) + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.succ_pos _
                nlinarith
              have hdiv_pos : 0 < r / uOf (Sum.inr i) := div_pos hr_pos (huOf_pos _)
              have hdiv_le : r / uOf (Sum.inr i) ≤ r := div_le_self hr_pos.le hu1
              have h3 := abs_lt.mp (ha_lt_M₀ (Sum.inr i)); dsimp [a] at h3
              exact ⟨by linarith, by linarith⟩
            · right; right
              simp only [Fin.ext_iff] at hj0 hj1 hjn2 hjn1
              dsimp only
              refine ⟨by omega, by omega, ?_⟩
              simp only [d, cexBlockEig1D, hj0, hj1, hjn2, hjn1, ↓reduceIte, mid]
              have : (0 : ℝ) ≤ ((gridEquiv m n (i, j)).1 : ℝ) := Nat.cast_nonneg _
              linarith
    have hhi_inj : Function.Injective (fun x : Fin m ⊕ Fin m ↦ a x + r * uOf x) := by
      intro x y heq
      by_contra hne
      have hax := abs_lt.mp (ha_lt_M₀ x); have hay := abs_lt.mp (ha_lt_M₀ y)
      rcases lt_or_gt_of_ne (hidx_inj.ne hne) with hlt | hgt
      · have hle : ((idx x + 1 : ℕ) : ℝ) + 1 ≤ ((idx y + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (idx x + 1) + 1 ≤ idx y + 1 by omega)
        have : r * L ≤ r * uOf y - r * uOf x := by dsimp [uOf]; nlinarith
        linarith
      · have hle : ((idx y + 1 : ℕ) : ℝ) + 1 ≤ ((idx x + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (idx y + 1) + 1 ≤ idx x + 1 by omega)
        have : r * L ≤ r * uOf x - r * uOf y := by dsimp [uOf]; nlinarith
        linarith
    have hmid_inj : Function.Injective (fun x : Fin m ⊕ Fin m ↦ a x - r / uOf x) := by
      intro x y heq
      dsimp only at heq
      by_cases haxy : a x = a y
      · rw [haxy] at heq
        have hdiv : r / uOf x = r / uOf y := by linarith
        have hu_eq : uOf x = uOf y := by
          have hx := (huOf_pos x).ne'; have hy := (huOf_pos y).ne'
          field_simp [hx, hy] at hdiv; nlinarith
        have hcast : ((idx x + 1 : ℕ) : ℝ) = ((idx y + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ (by linarith : L ≠ 0) hu_eq
        exact hidx_inj (Nat.succ.inj (Nat.cast_injective hcast))
      · exfalso
        have h1 : 1 / |a x - a y| < G := hG_bound haxy
        have habs_pos : 0 < |a x - a y| := abs_sub_pos.mpr haxy
        have hgap : 1 / G < |a x - a y| := by
          rw [div_lt_iff₀ hG_pos]; rw [div_lt_iff₀ habs_pos] at h1; linarith
        have hux_le : r / uOf x ≤ r / L := by
          dsimp [uOf]
          have : L ≤ L * ((idx x + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((idx x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            nlinarith
          exact div_le_div_of_nonneg_left hr_pos.le (by linarith) this
        have huy_le : r / uOf y ≤ r / L := by
          dsimp [uOf]
          have : L ≤ L * ((idx y + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((idx y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
            nlinarith
          exact div_le_div_of_nonneg_left hr_pos.le (by linarith) this
        have h2rL : 2 * (r / L) < 1 / G := by
          have hpos_m : 0 < (2 * M₀ + 1) / r := by positivity
          have h4rG : 4 * r * G < L := by dsimp [L]; linarith
          rw [show 2 * (r / L) = 2 * r / L by ring, div_lt_div_iff₀ (by linarith) hG_pos]
          linarith
        have hdiff_eq : a x - a y = r / uOf x - r / uOf y := by linarith
        have habs_le : |a x - a y| ≤ r / uOf x + r / uOf y := by
          rw [hdiff_eq]
          have hx0 : 0 ≤ r / uOf x := (div_pos hr_pos (huOf_pos x)).le
          have hy0 : 0 ≤ r / uOf y := (div_pos hr_pos (huOf_pos y)).le
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg hx0, abs_of_nonneg hy0])
        linarith
    intro p₁ p₂ hp
    rcases hcat p₁ with ⟨h1, h1b⟩ | ⟨h1, h1l, h1u⟩ | ⟨h1a, h1b, h1u⟩ <;>
      rcases hcat p₂ with ⟨h2, h2b⟩ | ⟨h2, h2l, h2u⟩ | ⟨h2a, h2b, h2u⟩
    · let tag1 : Fin m ⊕ Fin m := if p₁.2 = ⟨0, hn⟩ then Sum.inl p₁.1 else Sum.inr p₁.1
      let tag2 : Fin m ⊕ Fin m := if p₂.2 = ⟨0, hn⟩ then Sum.inl p₂.1 else Sum.inr p₂.1
      have hd1 : d p₁ = a tag1 + r * uOf tag1 := by
        rcases h1 with hj | hj <;>
          simp [tag1, d, cexBlockEig1D, hj, show ¬ n - 2 = 0 by omega,
            show ¬ n - 2 = 1 by omega, a]
      have hd2 : d p₂ = a tag2 + r * uOf tag2 := by
        rcases h2 with hj | hj <;>
          simp [tag2, d, cexBlockEig1D, hj, show ¬ n - 2 = 0 by omega,
            show ¬ n - 2 = 1 by omega, a]
      have htag := hhi_inj (by linarith : a tag1 + r * uOf tag1 = a tag2 + r * uOf tag2)
      have hn20 : (⟨n - 2, hn2_lt⟩ : Fin n) ≠ ⟨0, hn⟩ := by simp [Fin.ext_iff]; omega
      rcases h1 with hj1 | hj1 <;> rcases h2 with hj2 | hj2 <;>
        simp only [tag1, tag2, hj1, hj2, hn20, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at htag
      · exact Prod.ext htag (hj1.trans hj2.symm)
      · exact Prod.ext htag (hj1.trans hj2.symm)
    · linarith
    · linarith
    · linarith
    · let tag1 : Fin m ⊕ Fin m := if p₁.2 = ⟨1, h1_lt⟩ then Sum.inl p₁.1 else Sum.inr p₁.1
      let tag2 : Fin m ⊕ Fin m := if p₂.2 = ⟨1, h1_lt⟩ then Sum.inl p₂.1 else Sum.inr p₂.1
      have hd1 : d p₁ = a tag1 - r / uOf tag1 := by
        rcases h1 with hj | hj <;>
          simp [tag1, d, cexBlockEig1D, hj, show ¬ (1 : ℕ) = 0 by omega,
            show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega,
            show ¬ n - 1 = n - 2 by omega, a]
      have hd2 : d p₂ = a tag2 - r / uOf tag2 := by
        rcases h2 with hj | hj <;>
          simp [tag2, d, cexBlockEig1D, hj, show ¬ (1 : ℕ) = 0 by omega,
            show ¬ n - 1 = 0 by omega, show ¬ n - 1 = 1 by omega,
            show ¬ n - 1 = n - 2 by omega, a]
      have htag := hmid_inj (by linarith : a tag1 - r / uOf tag1 = a tag2 - r / uOf tag2)
      have hn11 : (⟨n - 1, hn1_lt⟩ : Fin n) ≠ ⟨1, h1_lt⟩ := by simp [Fin.ext_iff]; omega
      rcases h1 with hj1 | hj1 <;> rcases h2 with hj2 | hj2 <;>
        simp only [tag1, tag2, hj1, hj2, hn11, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at htag
      · exact Prod.ext htag (hj1.trans hj2.symm)
      · exact Prod.ext htag (hj1.trans hj2.symm)
    · linarith
    · linarith
    · linarith
    · have hd1 : d p₁ = mid p₁ := by
        simp [d, cexBlockEig1D, show p₁.2.1 ≠ 0 by omega, show p₁.2.1 ≠ 1 by omega,
          show p₁.2.1 ≠ n - 2 by omega, show p₁.2.1 ≠ n - 1 by omega]
      have hd2 : d p₂ = mid p₂ := by
        simp [d, cexBlockEig1D, show p₂.2.1 ≠ 0 by omega, show p₂.2.1 ≠ 1 by omega,
          show p₂.2.1 ≠ n - 2 by omega, show p₂.2.1 ≠ n - 1 by omega]
      rw [hd1, hd2] at hp; dsimp only [mid] at hp
      have hcast_eq : ((gridEquiv m n p₁).1 : ℝ) = ((gridEquiv m n p₂).1 : ℝ) := by linarith
      exact (gridEquiv m n).injective (Fin.ext (Nat.cast_injective hcast_eq))
  have hcard2 : 2 ≤ Fintype.card (Fin m × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_trans (by decide : 2 ≤ 6 * 6) (Nat.mul_le_mul (by omega) hn6)
  obtain ⟨S, hS_gt1, hS_simple⟩ := exists_gt_one_hasSimpleEigenvalues_smul_add hcard2 A₁ B P Q d
    hQP hconj hd_inj
  exact ⟨fun i ↦ uOf (Sum.inl i), fun i ↦ uOf (Sum.inr i), mid, S, hS_gt1, hS_simple⟩

/-- For all `6 ≤ n ≤ m`, `0 < h₁`, `0 < h₂`, `β : ℝ`, and `v : Fin m × Fin n → ℝ`, constructs
`K ∉ multipleEigenvalueSet2D D` (`D = stiffness2D h₁ h₂ v`) with `K (0, 5) = -1 < 0`, a homotopy
zero `(φ, 0, t)` on `t ∈ [0, 1)` vanishing on all rows `j ≤ 1`, and a zero-sum column-0 dependency
in `homotopyOp2D D K 0 t` witnessing linear dependence on `zeroRowSet (paramJac2D φ)`. -/
theorem exists_cex_col0_dependent_tridiagParam2D {m n : ℕ}
    (hn6 : 6 ≤ n) (hnm : n ≤ m) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (β : ℝ)
    (v : Fin m × Fin n → ℝ) :
    ∃ (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (t : ℝ),
      K ∉ multipleEigenvalueSet2D (stiffness2D h₁ h₂ v) ∧
      K (⟨0, by omega⟩, ⟨5, by omega⟩) < 0 ∧
      t ∈ Set.Ico 0 1 ∧
      extHomotopy2D (stiffness2D h₁ h₂ v) β h₁ h₂ φ 0 t K = 0 ∧
      (∀ (i : Fin m) (j : Fin n), j.1 ≤ 1 → φ (i, j) = 0) ∧
      (∀ q : Fin m × Fin n,
        ∑ i : Fin m, homotopyOp2D (stiffness2D h₁ h₂ v) K 0 t (i, ⟨0, by omega⟩) q = 0) ∧
      ¬ LinearIndependent ℝ
        (fun r : zeroRowSet (paramJac2D φ) ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K 0 t r.1) := by
  classical
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hn2_lt : n - 2 < n := by omega
  have hn1_lt : n - 1 < n := by omega
  let D := stiffness2D h₁ h₂ v
  let r : ℝ := 1 / (2 * h₂ ^ 2)
  have hr_pos : 0 < r := by positivity
  let c : ℝ := cexNormConst2D m h₁ h₂
  have hmhh : 0 < (m : ℝ) * h₁ * h₂ := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hc_pos : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr hmhh)
  let φ : Fin m × Fin n → ℝ := cexState2D m n h₁ h₂
  let α : Fin m → ℝ := fun k ↦ -∑ i : Fin m, D (i, ⟨0, hn⟩) (k, ⟨0, hn⟩)
  let γ : Fin m → ℝ := fun k ↦ -(D *ᵥ φ) (k, ⟨n - 1, hn1_lt⟩) / c - β * c ^ 2
  let K₀ : TridiagParam2D m n := fun ⟨i, c_idx⟩ ↦
    if c_idx.1 = 2 * (n - 1) then β * c ^ 2
    else if i.1 = 0 ∧ c_idx.1 = 5 then -1
    else 0
  obtain ⟨u₁, u₂, mid, S, hS_gt1, hS_simple⟩ := exists_cex_simpleEigenvalues_param1D hn6 hnm α γ
    hr_pos (randomBlockTridiag2D K₀ + D)
  let K₁ : TridiagParam2D m n := fun ⟨i, c_idx⟩ ↦
    cexBlockParam1D (α i) (γ i) (u₁ i) (u₂ i) r (fun j ↦ mid (i, j)) c_idx
  let A₁ := randomBlockTridiag2D K₁
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  let K : TridiagParam2D m n := S • K₁ + K₀
  let t : ℝ := 1 - S⁻¹
  have ht_mem : t ∈ Set.Ico 0 1 := by
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hS_gt1.le), ?_⟩
    have : 0 < S⁻¹ := inv_pos.mpr hS_pos
    dsimp [t]; linarith
  have h1t : 1 - t = S⁻¹ := by dsimp [t]; ring
  have hlinK : randomBlockTridiag2D K = S • A₁ + randomBlockTridiag2D K₀ := by
    ext p q
    simp only [K, A₁, randomBlockTridiag2D_apply, tridiagBlock1D_apply, Matrix.add_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hK_not_mult : K ∉ multipleEigenvalueSet2D D :=
    notMem_multipleEigenvalueSet2D_of_hasSimpleEigenvalues
      (by rw [hlinK, add_assoc]; exact hS_simple)
  have hK5_neg : K (⟨0, hm⟩, ⟨5, by omega⟩) < 0 := by
    have hK5 : K (⟨0, hm⟩, ⟨5, by omega⟩) = -1 := by
      have hK1_5 : K₁ (⟨0, hm⟩, ⟨5, by omega⟩) = 0 :=
        cexBlockParam1D_odd_zero hn6 _ _ _ _ _ _ 2 (by decide) (by omega) _
      have hK0_5 : K₀ (⟨0, hm⟩, ⟨5, by omega⟩) = -1 := by
        simp only [K₀, show ¬ (5 : ℕ) = 2 * (n - 1) by omega, and_self, ↓reduceIte]
      simp only [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hK1_5, hK0_5]; ring
    linarith
  have hhom0 : extHomotopy2D D β h₁ h₂ φ 0 t K = 0 := by
    rw [extHomotopy2D_def, homotopy2D_def, Prod.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · have hAK : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) =
          A₁ *ᵥ φ + S⁻¹ • (randomBlockTridiag2D K₀ *ᵥ φ) := by
        rw [h1t, hlinK, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul,
          inv_mul_cancel₀ hS_pos.ne', one_smul]
      rw [hAK]
      ext ⟨i, j⟩
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
        sub_zero]
      by_cases hjn1 : j.1 = n - 1
      · have hj_eq : j = ⟨n - 1, hn1_lt⟩ := Fin.ext hjn1
        subst hj_eq
        have h0_n1 : 0 < n - 1 := by omega
        have hn1_nlt : ¬ n - 1 + 1 < n := by omega
        have hA1 : (A₁ *ᵥ φ) (i, ⟨n - 1, hn1_lt⟩) = γ i * c := by
          rw [show A₁ = randomBlockTridiag2D K₁ from rfl, randomBlockTridiag2D_mulVec_apply]
          simp only [hn1_nlt, h0_n1, ↓reduceDIte, φ, cexState2D,
            show ¬ n - 1 - 1 = n - 1 by omega, ↓reduceIte, mul_zero, add_zero]
          rw [show K₁ (i, ⟨2 * (n - 1), _⟩) = γ i from cexBlockParam1D_n1 hn6 _ _ _ _ _ _ _]
        have hK0 : (randomBlockTridiag2D K₀ *ᵥ φ) (i, ⟨n - 1, hn1_lt⟩) = β * c ^ 2 * c := by
          rw [randomBlockTridiag2D_mulVec_apply]
          simp only [hn1_nlt, h0_n1, ↓reduceDIte, φ, cexState2D,
            show ¬ n - 1 - 1 = n - 1 by omega, ↓reduceIte, mul_zero, add_zero, K₀]; rfl
        have hcub : vecCube φ (i, ⟨n - 1, hn1_lt⟩) = c ^ 3 := by
          simp [vecCube_apply, φ, cexState2D, c]
        rw [hA1, hK0, hcub]; dsimp only [γ, t]; field_simp [hc_pos.ne']; ring
      · by_cases hjn2 : j.1 = n - 2
        · have hj_eq : j = ⟨n - 2, hn2_lt⟩ := Fin.ext hjn2
          subst hj_eq
          have h0_n2 : 0 < n - 2 := by omega
          have hA1 : (A₁ *ᵥ φ) (i, ⟨n - 2, hn2_lt⟩) = r * c := by
            rw [show A₁ = randomBlockTridiag2D K₁ from rfl, randomBlockTridiag2D_mulVec_apply]
            simp only [hn1_lt, h0_n2, ↓reduceDIte, φ, cexState2D,
              show ¬ n - 2 = n - 1 by omega, show n - 2 + 1 = n - 1 by omega,
              show ¬ n - 2 - 1 = n - 1 by omega, ↓reduceIte, mul_zero, zero_add, add_zero]
            rw [show K₁ (i, ⟨2 * (n - 2) + 1, _⟩) = r from
              cexBlockParam1D_n2_odd hn6 _ _ _ _ _ _ _]
          have hK0 : (randomBlockTridiag2D K₀ *ᵥ φ) (i, ⟨n - 2, hn2_lt⟩) = 0 := by
            rw [randomBlockTridiag2D_mulVec_apply]
            simp only [hn1_lt, h0_n2, ↓reduceDIte, φ, cexState2D,
              show ¬ n - 2 = n - 1 by omega, show n - 2 + 1 = n - 1 by omega,
              show ¬ n - 2 - 1 = n - 1 by omega, ↓reduceIte, mul_zero, zero_mul,
              add_zero, K₀, show ¬ 2 * (n - 2) + 1 = 2 * (n - 1) by omega,
              show ¬ 2 * (n - 2) + 1 = 5 by omega, and_false]
          have hD2 : (D *ᵥ φ) (i, ⟨n - 2, hn2_lt⟩) = -r * c := by
            dsimp only [D]
            rw [stiffness2D_mulVec_apply, NumericalAnalysis.dirichletLaplacian2DApply_def]
            simp only [hn1_lt, h0_n2, ↓reduceDIte, φ, cexState2D,
              show ¬ n - 2 = n - 1 by omega, show n - 2 + 1 = n - 1 by omega,
              show ¬ n - 2 - 1 = n - 1 by omega, ↓reduceIte, dite_eq_ite, ite_self]
            dsimp only [c, r, Pi.zero_apply]; ring
          have hcub : vecCube φ (i, ⟨n - 2, hn2_lt⟩) = 0 := by
            simp [vecCube_apply, φ, cexState2D, show ¬ n - 2 = n - 1 by omega]
          rw [hA1, hK0, hD2, hcub]; ring
        · have hA1 : (A₁ *ᵥ φ) (i, j) = 0 := by
            rw [show A₁ = randomBlockTridiag2D K₁ from rfl, randomBlockTridiag2D_mulVec_apply]
            simp [φ, cexState2D, hjn1, show ¬ j.1 + 1 = n - 1 by omega,
              show ¬ j.1 - 1 = n - 1 by omega]
          have hK0 : (randomBlockTridiag2D K₀ *ᵥ φ) (i, j) = 0 := by
            rw [randomBlockTridiag2D_mulVec_apply]
            simp [φ, cexState2D, hjn1, show ¬ j.1 + 1 = n - 1 by omega,
              show ¬ j.1 - 1 = n - 1 by omega]
          have hDj : (D *ᵥ φ) (i, j) = 0 := by
            dsimp [D]
            rw [stiffness2D_mulVec_apply, NumericalAnalysis.dirichletLaplacian2DApply_def]
            simp [φ, cexState2D, hjn1, show ¬ j.1 + 1 = n - 1 by omega,
              show ¬ j.1 - 1 = n - 1 by omega]
          have hcub : vecCube φ (i, j) = 0 := by simp [vecCube_apply, φ, cexState2D, hjn1]
          rw [hA1, hK0, hDj, hcub]; ring
    · have hdot : dotProduct φ φ = 1 / (h₁ * h₂) := by
        have hsum : dotProduct φ φ = ∑ _i : Fin m, c * c := by
          rw [dotProduct, Fintype.sum_prod_type]
          change (∑ _i : Fin m, ∑ j : Fin n,
            (if j.1 = n - 1 then c else 0) * (if j.1 = n - 1 then c else 0)) = _
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpt : ∀ j : Fin n,
              (if j.1 = n - 1 then c else 0) * (if j.1 = n - 1 then c else 0) =
                if j = ⟨n - 1, hn1_lt⟩ then c * c else 0 := fun j ↦ by
            by_cases hj : j = ⟨n - 1, hn1_lt⟩
            · subst hj; simp
            · have hne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
              simp [hj, hne]
          simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [c, cexNormConst2D]
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
        have hsq := Real.mul_self_sqrt hmhh.le
        field_simp [hmhh.ne', (Real.sqrt_pos.mpr hmhh).ne', hh₁.ne', hh₂.ne', hm_ne]
        linarith
      rw [hdot]; ring
  have hrow0 : ∀ q : Fin m × Fin n, ∑ i : Fin m, homotopyOp2D D K 0 t (i, ⟨0, hn⟩) q = 0 := by
    rintro ⟨k, ℓ⟩
    by_cases hℓ0 : ℓ.1 = 0
    · have hℓ_eq : ℓ = ⟨0, hn⟩ := Fin.ext hℓ0
      subst hℓ_eq
      have hterm : ∀ i : Fin m, homotopyOp2D D K 0 t (i, ⟨0, hn⟩) (k, ⟨0, hn⟩) =
          (if i = k then α k else 0) + D (i, ⟨0, hn⟩) (k, ⟨0, hn⟩) := fun i ↦ by
        by_cases hik : i = k
        · subst hik
          rw [homotopyOp2D_def]
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, zero_smul,
            Matrix.zero_apply, sub_zero, randomBlockTridiag2D_apply, ↓reduceIte,
            tridiagBlock1D_diag, smul_eq_mul]
          have hK00 : (1 - t) * K (i, ⟨0, by omega⟩) = α i := by
            rw [h1t]; simp [K, K₁, K₀, cexBlockParam1D, show ¬ (0 : ℕ) = 2 * (n - 1) by omega,
              inv_mul_cancel_left₀ hS_pos.ne']
          simp [hK00]
        · rw [homotopyOp2D_def]; simp [hik, randomBlockTridiag2D_apply]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [α]; ring
    · by_cases hℓ1 : ℓ.1 = 1
      · have hℓ_eq : ℓ = ⟨1, h1_lt⟩ := Fin.ext hℓ1
        subst hℓ_eq
        have hterm : ∀ i : Fin m, homotopyOp2D D K 0 t (i, ⟨0, hn⟩) (k, ⟨1, h1_lt⟩) = 0 :=
          fun i ↦ by
            by_cases hik : i = k
            · subst hik
              dsimp only [D]
              rw [homotopyOp2D_stiffness2D_vert_super h₁ h₂ v K 0 t i ⟨0, hn⟩
                ⟨1, h1_lt⟩ rfl, h1t]
              have hK01 : S⁻¹ * K (i, ⟨1, by omega⟩) = r := by
                simp [K, K₁, K₀, cexBlockParam1D, show ¬ (1 : ℕ) = 2 * (n - 1) by omega,
                  inv_mul_cancel_left₀ hS_pos.ne']
              dsimp at hK01 ⊢; rw [hK01]; dsimp [r]; ring
            · have hnadj : ¬ GridAdj (i, ⟨0, hn⟩) (k, ⟨1, h1_lt⟩) := by
                rw [gridAdj_iff_cases]; simp [hik, Fin.ext_iff]
              exact homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K 0 t _ _
                (fun h ↦ hik (congrArg Prod.fst h)) hnadj
        simp [hterm]
      · have hterm : ∀ i : Fin m, homotopyOp2D D K 0 t (i, ⟨0, hn⟩) (k, ℓ) = 0 := fun i ↦ by
          have hpq : (i, ⟨0, hn⟩) ≠ (k, ℓ) :=
            fun h ↦ hℓ0 (congrArg Fin.val (congrArg Prod.snd h)).symm
          have hnadj : ¬ GridAdj (i, ⟨0, hn⟩) (k, ℓ) := by rw [gridAdj_iff]; dsimp; omega
          exact homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K 0 t _ _ hpq hnadj
        simp [hterm]
  have hcol0_zero : ∀ i : Fin m, (i, ⟨0, hn⟩) ∈ zeroRowSet (paramJac2D φ) := fun i ↦ by
    rw [← compl_compl (zeroRowSet _), compl_zeroRowSet_eq_nonzeroRowSet, Set.mem_compl_iff,
      mem_nonzeroRowSet_paramJac2D_iff]
    push Not
    exact ⟨by simp [φ, cexState2D, show ¬ (0 : ℕ) = n - 1 by omega],
      fun _ ↦ by simp [φ, cexState2D, show ¬ (0 + 1 : ℕ) = n - 1 by omega],
      fun h ↦ (Nat.not_lt_zero 0 h).elim⟩
  have hnli : ¬ LinearIndependent ℝ
      (fun r_row : zeroRowSet (paramJac2D φ) ↦ homotopyOp2D D K 0 t r_row.1) := by
    rw [Fintype.linearIndependent_iff]; push Not
    let emb : Fin m → zeroRowSet (paramJac2D φ) := fun i ↦ ⟨(i, ⟨0, hn⟩), hcol0_zero i⟩
    let S0 : Finset (zeroRowSet (paramJac2D φ)) := Finset.univ.image emb
    refine ⟨fun r_row ↦ if r_row ∈ S0 then 1 else 0, ?_, emb ⟨0, hm⟩,
      by simp [S0, Finset.mem_image]⟩
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hpt : ∀ r_row : zeroRowSet (paramJac2D φ),
        (if r_row ∈ S0 then (1 : ℝ) else 0) * homotopyOp2D D K 0 t r_row.1 q =
          if r_row ∈ S0 then homotopyOp2D D K 0 t r_row.1 q else 0 := fun r_row ↦ by
      split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S0) = S0 := by ext x; simp
    rw [hfilt, Finset.sum_image (fun i₁ _ i₂ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h))]
    exact hrow0 q
  refine ⟨K, φ, t, hK_not_mult, hK5_neg, ht_mem, hhom0, fun i j hj ↦ ?_, hrow0, hnli⟩
  simp [φ, cexState2D, show ¬ j.1 = n - 1 by omega]

end Papers.arxiv_2101_09043
