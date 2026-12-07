module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.SubstParam

/-!
# Generating-Series Recursions for $Q_{k, m}$

This module establishes the generating-series identities of Section 3 (`genSeriesLast_one`,
`genSeriesLast_firstSummand`, `genSeriesLast_secondSummand`, `genSeriesLast_thirdSummand`,
`genSeriesLast_succ`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».genSeriesLast_one`: generating-series identity for $Q_{k, 1}$.
- `Papers.«arxiv-2107.09149».firstSummandSeries`,
  `Papers.«arxiv-2107.09149».secondSummandSeries`,
  `Papers.«arxiv-2107.09149».thirdSummandSeries`: generating series of the three summand families
  in the decomposition of $Q_{k, m}$.
- `Papers.«arxiv-2107.09149».genSeriesLast_firstSummand`,
  `Papers.«arxiv-2107.09149».genSeriesLast_secondSummand`,
  `Papers.«arxiv-2107.09149».genSeriesLast_thirdSummand`,
  `Papers.«arxiv-2107.09149».genSeriesLast_succ`: generating-series identities for the three
  summand families and full recursion for $Q_{k, m}$ ($m \ge 2$).

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 3, `\label{P:Q_k1}` (p. 7, lines 472–485): `genSeriesLast_one`.
- Section 3, Eq. (3.1), Eq. (3.2), `\label{P:3rd_summand}`, and the $Q_{k, m}$ shift recursion
  display on line 587 (pp. 7–9, lines 513–590): `firstSummandSeries`, `secondSummandSeries`,
  `thirdSummandSeries`, `genSeriesLast_firstSummand`, `genSeriesLast_secondSummand`,
  `genSeriesLast_thirdSummand`, `genSeriesLast_succ`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2107_09149

/-! ### 1. Proposition 3.6 ($Q_{k, 1}$) -/

private theorem coeff_rename_genSeries_lt {R : Type*} [CommRing R] {i k : ℕ} (hik : i < k)
    (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.rename (embedVars hik.le) (genSeries R i)) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i → 1 ≤ a j) ∧
          (∀ j : Fin k, i ≤ j.1 → a j = 0) then
        algebraMap ℤ R ((intervalPoly (YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1)).coeff
          (e (Fin.last k)))
      else 0 := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [genSeries_zero, map_one, MvPowerSeries.coeff_one]; dsimp only
    set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
    by_cases he0 : e = 0
    · subst he0; rw [ite_eq_left rfl]
      have hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < 0 → 1 ≤ a j) ∧
          (∀ j : Fin k, 0 ≤ j.1 → a j = 0) :=
        ⟨fun _ _ _ ↦ by simp [a], fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          fun _ _ ↦ by simp [a]⟩
      rw [dite_eq_left hv]
      have hbot : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a j) hv.1 = ⊥ := by
        refine YoungDiagram.rowLen_injective (funext fun m ↦ ?_)
        by_cases hmk : m < k
        · rw [rowLen_ofRowLensFin_nat hmk, hv.2.2 ⟨m, hmk⟩ (Nat.zero_le _),
            YoungDiagram.rowLen_bot]
        · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hmk),
            YoungDiagram.rowLen_bot]
      rw [hbot, intervalPoly_bot, Finsupp.zero_apply, AddMonoidAlgebra.coeff_one_zero, map_one]
    · rw [ite_eq_right he0]
      by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < 0 → 1 ≤ a j) ∧
          (∀ j : Fin k, 0 ≤ j.1 → a j = 0)
      · rw [dite_eq_left hv]
        have hbot : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a j) hv.1 = ⊥ := by
          refine YoungDiagram.rowLen_injective (funext fun m ↦ ?_)
          by_cases hmk : m < k
          · rw [rowLen_ofRowLensFin_nat hmk, hv.2.2 ⟨m, hmk⟩ (Nat.zero_le _),
              YoungDiagram.rowLen_bot]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hmk),
              YoungDiagram.rowLen_bot]
        have hlast_ne : e (Fin.last k) ≠ 0 := by
          intro hlast0; apply he0; ext s
          cases s using Fin.lastCases with
          | last => exact hlast0
          | cast j => exact hv.2.2 j (Nat.zero_le _)
        rw [hbot, intervalPoly_bot, Polynomial.coeff_one, ite_eq_right hlast_ne, map_zero]
      · rw [dite_eq_right hv]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hi_lt : i - 1 < k := by omega
    have hdiff : MvPowerSeries.rename (embedVars hik.le) (genSeries R i) =
        (∑ j ∈ Finset.range (i + 1),
          if hjk : j ≤ k then MvPowerSeries.rename (embedVars hjk) (genSeries R j) else 0) -
        (∑ j ∈ Finset.range i,
          if hjk : j ≤ k then MvPowerSeries.rename (embedVars hjk) (genSeries R j) else 0) := by
      rw [Finset.sum_range_succ, dite_eq_left hik.le, add_sub_cancel_left]
    rw [hdiff, map_sub, coeff_sum_range_rename_genSeries R (by omega) (by omega),
      coeff_sum_range_rename_genSeries R hi1 hik.le]
    dsimp only
    set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
    by_cases h1 : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, i + 1 - 1 ≤ j.1 → a j = 0
    · rw [dite_eq_left h1]
      by_cases h2 : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, i - 1 ≤ j.1 → a j = 0
      · rw [dite_eq_left h2, sub_self, dite_eq_right]
        rintro ⟨_, hpos, _⟩
        have := hpos ⟨i - 1, hi_lt⟩ (by dsimp; omega)
        have hz := h2.2 ⟨i - 1, hi_lt⟩ le_rfl
        omega
      · rw [dite_eq_right h2, sub_zero]
        have hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i → 1 ≤ a j) ∧
            (∀ j : Fin k, i ≤ j.1 → a j = 0) := by
          refine ⟨h1.1, fun j hj ↦ ?_, fun j hj ↦ h1.2 j (by omega)⟩
          have hpos_i : 1 ≤ a ⟨i - 1, hi_lt⟩ := by
            by_contra h0
            apply h2
            refine ⟨h1.1, fun j' hj' ↦ ?_⟩
            by_cases hlt : j'.1 = i - 1
            · have hj'' : j' = ⟨i - 1, hi_lt⟩ := Fin.ext hlt
              rw [hj'']; omega
            · exact h1.2 j' (by omega)
          exact le_trans hpos_i (h1.1 (show j.1 ≤ i - 1 by omega))
        rw [dite_eq_left hv]
    · have nh2 : ¬(Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, i - 1 ≤ j.1 → a j = 0) :=
        fun h2 ↦ h1 ⟨h2.1, fun j hj ↦ h2.2 j (by omega)⟩
      have nhv : ¬(Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, j.1 < i → 1 ≤ a j) ∧
          (∀ j : Fin k, i ≤ j.1 → a j = 0)) :=
        fun hv ↦ h1 ⟨hv.1, fun j hj ↦ hv.2.2 j (by omega)⟩
      rw [dite_eq_right h1, dite_eq_right nh2, sub_zero, dite_eq_right nhv]

/-- Generating-series identity for $Q_{k, 1}$ (`1 ≤ k`):
$$Q_{k, 1} = x_k Q_{k-1} + y^k p_k \sum_{j=0}^{k-1} Q_j.$$ -/
theorem genSeriesLast_one (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    genSeriesLast R k 1 =
      MvPowerSeries.X (Fin.castSucc ⟨k - 1, by omega⟩) *
          MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries R (k - 1)) +
        MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k *
          ∑ j ∈ Finset.range k,
            if hjk : j ≤ k then MvPowerSeries.rename (embedVars hjk) (genSeries R j) else 0 := by
  have hkm : k - 1 < k := by omega
  ext e
  rw [map_add, coeff_genSeriesLast]; dsimp only
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
  have ht1 : MvPowerSeries.coeff e (MvPowerSeries.X (Fin.castSucc ⟨k - 1, hkm⟩) *
      MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries R (k - 1))) =
      if h : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1 then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        algebraMap ℤ R ((intervalPoly (takeRows lam (k - 1))).coeff (e (Fin.last k)))
      else 0 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hle : Finsupp.single (Fin.castSucc (⟨k - 1, hkm⟩ : Fin k)) 1 ≤ e
    · rw [ite_eq_left hle, coeff_rename_genSeries_lt hkm]; dsimp only
      set e' := e - Finsupp.single (Fin.castSucc (⟨k - 1, hkm⟩ : Fin k)) 1
      set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
      have ha'_val : ∀ j : Fin k, a' j = if j.1 = k - 1 then a j - 1 else a j := by
        intro j
        dsimp only [a', e', a]
        rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
          Finsupp.tsub_apply]
        by_cases hj : j.1 = k - 1
        · have hj' : j = ⟨k - 1, hkm⟩ := Fin.ext hj
          rw [hj', ite_eq_left rfl, Finsupp.single_eq_same]
        · have hne : Fin.castSucc j ≠ Fin.castSucc ⟨k - 1, hkm⟩ :=
            Fin.castSucc_inj.ne.mpr fun h ↦ hj (congrArg Fin.val h)
          rw [ite_eq_right hj, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
      have ha_last : 1 ≤ a ⟨k - 1, hkm⟩ := by
        have := hle (Fin.castSucc ⟨k - 1, hkm⟩)
        rw [Finsupp.single_eq_same] at this
        simpa [a] using this
      have hlast_e' : e' (Fin.last k) = e (Fin.last k) := by
        dsimp only [e']
        rw [Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Fin.castSucc_lt_last ⟨k - 1, hkm⟩).ne.symm, Nat.sub_zero]
      rw [hlast_e']
      have hequiv : (Antitone (fun j : Fin k ↦ a' j) ∧ (∀ j : Fin k, j.1 < k - 1 → 1 ≤ a' j) ∧
          (∀ j : Fin k, k - 1 ≤ j.1 → a' j = 0)) ↔
          (Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
            a ⟨k - 1, hkm⟩ = 1) := by
        constructor
        · rintro ⟨hanti', hpos', hzero'⟩
          have ha_last1 : a ⟨k - 1, hkm⟩ = 1 := by
            have := hzero' ⟨k - 1, hkm⟩ le_rfl
            rw [ha'_val, ite_eq_left rfl] at this; omega
          refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, ha_last1⟩
          · dsimp only
            by_cases h2 : j₂.1 = k - 1
            · rw [show j₂ = ⟨k - 1, hkm⟩ from Fin.ext h2, ha_last1]
              by_cases h1 : j₁.1 = k - 1
              · rw [show j₁ = ⟨k - 1, hkm⟩ from Fin.ext h1, ha_last1]
              · have := hpos' j₁ (by have := j₁.isLt; omega)
                rwa [ha'_val j₁, ite_eq_right h1] at this
            · have h1 : j₁.1 ≠ k - 1 := by have := j₂.isLt; have : j₁.1 ≤ j₂.1 := hj; omega
              have := hanti' hj; dsimp only at this
              rwa [ha'_val j₂, ite_eq_right h2, ha'_val j₁, ite_eq_right h1] at this
          · by_cases hj : j.1 = k - 1
            · rw [show j = ⟨k - 1, hkm⟩ from Fin.ext hj, ha_last1]
            · have := hpos' j (by have := j.isLt; omega)
              rwa [ha'_val j, ite_eq_right hj] at this
        · rintro ⟨hanti, hpos, ha_last1⟩
          refine ⟨fun j₁ j₂ hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · dsimp only
            rw [ha'_val j₂, ha'_val j₁]
            split_ifs with h2 h1 h1
            · exact Nat.sub_le_sub_right (hanti hj) 1
            · rw [show j₂ = ⟨k - 1, hkm⟩ from Fin.ext h2, ha_last1, Nat.sub_self]
              exact Nat.zero_le _
            · exfalso; have := j₂.isLt; have : j₁.1 ≤ j₂.1 := hj; omega
            · exact hanti hj
          · rw [ha'_val j, ite_eq_right (by omega)]; exact hpos j
          · have hjk : j.1 = k - 1 := by have := j.isLt; omega
            rw [ha'_val j, ite_eq_left hjk, show j = ⟨k - 1, hkm⟩ from Fin.ext hjk, ha_last1]
      by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1
      · rw [dite_eq_left (hequiv.mpr hv), dite_eq_left hv]
        have hdiag : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j) (hequiv.mpr hv).1 =
            takeRows (YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a j) hv.1) (k - 1) := by
          refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_takeRows]
          by_cases hi : i < k - 1
          · rw [ite_eq_left hi, rowLen_ofRowLensFin_nat (by omega : i < k),
              rowLen_ofRowLensFin_nat (by omega : i < k), ha'_val, ite_eq_right (by dsimp; omega)]
          · rw [ite_eq_right hi]
            by_cases hik : i < k
            · rw [rowLen_ofRowLensFin_nat hik, ha'_val, ite_eq_left (by dsimp; omega),
                show (⟨i, hik⟩ : Fin k) = ⟨k - 1, hkm⟩ from Fin.ext (by dsimp; omega), hv.2.2]
            · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hik)
        rw [hdiag]
      · rw [dite_eq_right (mt hequiv.mp hv), dite_eq_right hv]
    · rw [ite_eq_right hle, dite_eq_right]
      rintro ⟨_, hpos, _⟩
      apply hle
      intro s
      cases s using Fin.lastCases with
      | last =>
        rw [Finsupp.single_eq_of_ne (Fin.castSucc_lt_last ⟨k - 1, hkm⟩).ne.symm]
        exact Nat.zero_le _
      | cast j =>
        by_cases hj : j = ⟨k - 1, hkm⟩
        · subst hj; rw [Finsupp.single_eq_same]
          simpa [a] using hpos ⟨k - 1, hkm⟩
        · rw [Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hj)]
          exact Nat.zero_le _
  have ht2 : MvPowerSeries.coeff e (MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k *
      ∑ j ∈ Finset.range k,
        if hjk : j ≤ k then MvPowerSeries.rename (embedVars hjk) (genSeries R j) else 0) =
      if h : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1 then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        algebraMap ℤ R ((Polynomial.X ^ k * intervalPoly (rowDecrement lam)).coeff (e (Fin.last k)))
      else 0 := by
    rw [yrPow_mul_squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hle : yrMonomialExp k k ≤ e
    · rw [ite_eq_left hle, coeff_sum_range_rename_genSeries R hk le_rfl]; dsimp only
      set e' := e - yrMonomialExp k k
      set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
      have ha'_val : ∀ j : Fin k, a' j = a j - 1 := by
        intro j
        dsimp only [a', e', a]
        rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
          Finsupp.tsub_apply, yrMonomialExp_castSucc, ite_eq_left j.isLt]
      have ha_pos : ∀ j : Fin k, 1 ≤ a j := fun j ↦ by
        have := hle (Fin.castSucc j)
        rw [yrMonomialExp_castSucc, ite_eq_left j.isLt] at this
        simpa [a] using this
      have he_last : k ≤ e (Fin.last k) := by
        have := hle (Fin.last k)
        rwa [yrMonomialExp_last] at this
      have he'_last : e' (Fin.last k) = e (Fin.last k) - k := by
        simp [e', Finsupp.tsub_apply, yrMonomialExp_last]
      rw [he'_last]
      have hequiv : (Antitone (fun j : Fin k ↦ a' j) ∧ ∀ j : Fin k, k - 1 ≤ j.1 → a' j = 0) ↔
          (Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
            a ⟨k - 1, hkm⟩ = 1) := by
        constructor
        · rintro ⟨hanti', hzero'⟩
          refine ⟨fun j₁ j₂ hj ↦ ?_, ha_pos, ?_⟩
          · dsimp only
            have h1 := ha_pos j₁; have h2 := ha_pos j₂
            have := hanti' hj; dsimp only at this
            rw [ha'_val, ha'_val] at this; omega
          · have := hzero' ⟨k - 1, hkm⟩ le_rfl
            have hk1 := ha_pos ⟨k - 1, hkm⟩
            rw [ha'_val] at this; omega
        · rintro ⟨hanti, _, hlast1⟩
          refine ⟨fun j₁ j₂ hj ↦ ?_, fun j hj ↦ ?_⟩
          · dsimp only; rw [ha'_val, ha'_val]; exact Nat.sub_le_sub_right (hanti hj) 1
          · have hjk : j = ⟨k - 1, hkm⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
            rw [ha'_val, hjk, hlast1]
      by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1
      · rw [dite_eq_left (hequiv.mpr hv), dite_eq_left hv]
        have hdiag : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j) (hequiv.mpr hv).1 =
            rowDecrement (YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a j) hv.1) := by
          refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_rowDecrement]
          by_cases hi : i < k
          · rw [rowLen_ofRowLensFin_nat hi, rowLen_ofRowLensFin_nat hi, ha'_val]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
              YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
        rw [hdiag, Polynomial.coeff_X_pow_mul', ite_eq_left he_last]
      · rw [dite_eq_right (mt hequiv.mp hv), dite_eq_right hv]
    · rw [ite_eq_right hle]
      by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1
      · rw [dite_eq_left hv]; dsimp only
        by_cases hlast : k ≤ e (Fin.last k)
        · exfalso; apply hle
          intro s
          cases s using Fin.lastCases with
          | last => simpa [yrMonomialExp_last] using hlast
          | cast j =>
            rw [yrMonomialExp_castSucc, ite_eq_left j.isLt]
            simpa [a] using hv.2.1 j
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlast, map_zero]
      · rw [dite_eq_right hv]
  rw [ht1, ht2]
  by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j
  · rw [dite_eq_left hv]
    set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hv.1
    have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hv.1 hv.2
    by_cases hlast : lam.rowLen (k - 1) = 1
    · have hlast' : a ⟨k - 1, hkm⟩ = 1 := by
        have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
        omega
      have hv' : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1 := ⟨hv.1, hv.2, hlast'⟩
      rw [ite_eq_left ⟨hlen, hlast⟩, dite_eq_left hv', dite_eq_left hv',
        intervalPoly_of_mem_partitionsOfLenLast_one hk ⟨hlen, hlast⟩,
        Polynomial.coeff_add, map_add]
    · have hlast' : a ⟨k - 1, hkm⟩ ≠ 1 := by
        have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
        omega
      have nhv' : ¬(Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = 1) := fun h ↦ hlast' h.2.2
      rw [ite_eq_right (fun h ↦ hlast h.2), dite_eq_right nhv', dite_eq_right nhv', add_zero]
  · have nhv' : ¬(Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
        a ⟨k - 1, hkm⟩ = 1) := fun h ↦ hv ⟨h.1, h.2.1⟩
    rw [dite_eq_right hv, dite_eq_right nhv', dite_eq_right nhv', add_zero]

/-! ### 2. Equations (3.1)–(3.2) and Proposition 3.8 ($Q_{k, m}$ for $m \ge 2$) -/

/-- Generating series $\sum_{\lambda \in \Lambda(k, m)} P_{\rho(\lambda)}(y) \mathbf{x}^\lambda$
of the first summand in the $Q_{k, m}$ decomposition. -/
noncomputable def firstSummandSeries (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  fun e ↦
    let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
    if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
      let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
      if lam ∈ PartitionsOfLenLast k m then
        algebraMap ℤ R ((intervalPoly (rowDecrement lam)).coeff (e (Fin.last k)))
      else 0
    else 0

theorem coeff_firstSummandSeries (R : Type*) [CommRing R] (k m : ℕ) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (firstSummandSeries R k m) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        if lam ∈ PartitionsOfLenLast k m then
          algebraMap ℤ R ((intervalPoly (rowDecrement lam)).coeff (e (Fin.last k)))
        else 0
      else 0 := rfl

/-- Generating series $\sum_{\lambda \in \Lambda(k, m)} P_{(\lambda_k)^k, \lambda}(y)
\mathbf{x}^\lambda$ of the second summand in the $Q_{k, m}$ decomposition. -/
noncomputable def secondSummandSeries (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  fun e ↦
    let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
    if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
      let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
      if lam ∈ PartitionsOfLenLast k m then
        algebraMap ℤ R
          ((skewIntervalPoly (rectDiagram k (lam.rowLen (k - 1))) lam).coeff (e (Fin.last k)))
      else 0
    else 0

theorem coeff_secondSummandSeries (R : Type*) [CommRing R] (k m : ℕ) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (secondSummandSeries R k m) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        if lam ∈ PartitionsOfLenLast k m then
          algebraMap ℤ R
            ((skewIntervalPoly (rectDiagram k (lam.rowLen (k - 1))) lam).coeff (e (Fin.last k)))
        else 0
      else 0 := rfl

/-- Generating series $\sum_{\lambda \in \Lambda(k, m)} P_{(\lambda_r)^r, \lambda(r)}(y)
P_{\rho(\lambda(r)^c)}(y) \mathbf{x}^\lambda$ of the $r$-th third-family summand in the $Q_{k, m}$
decomposition. -/
noncomputable def thirdSummandSeries (R : Type*) [CommRing R] (r k m : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  fun e ↦
    let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
    if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
      let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
      if lam ∈ PartitionsOfLenLast k m then
        algebraMap ℤ R
          ((skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
            intervalPoly (rowDecrement (dropRows lam r))).coeff (e (Fin.last k)))
      else 0
    else 0

theorem coeff_thirdSummandSeries (R : Type*) [CommRing R] (r k m : ℕ) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (thirdSummandSeries R r k m) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
      if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        if lam ∈ PartitionsOfLenLast k m then
          algebraMap ℤ R
            ((skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
              intervalPoly (rowDecrement (dropRows lam r))).coeff (e (Fin.last k)))
        else 0
      else 0 := rfl

/-- First summand of the $Q_{k, m}$ recursion (Eq. 3.1): for `1 ≤ k` and `2 ≤ m`,
`firstSummandSeries R k m = squareFreeMonomial R k k * genSeriesLast R k (m - 1)`. -/
theorem genSeriesLast_firstSummand (R : Type*) [CommRing R] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 2 ≤ m) :
    firstSummandSeries R k m = squareFreeMonomial R k k * genSeriesLast R k (m - 1) := by
  have hkm : k - 1 < k := by omega
  ext e
  rw [coeff_firstSummandSeries, squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul,
    one_mul]
  dsimp only
  let pExp : Fin (k + 1) →₀ ℕ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k), Finsupp.single (Fin.castSucc i) 1
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
  by_cases hle : pExp ≤ e
  · rw [ite_eq_left hle, coeff_genSeriesLast]; dsimp only
    set e' := e - pExp
    set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
    have ha'_val : ∀ j : Fin k, a' j = a j - 1 := by
      intro j
      dsimp only [a', e', a]
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · rw [Finsupp.single_eq_same]
      · intro i _ hij; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij.symm)
      · intro hni; exfalso; exact hni (by simp)
    have he'_last : e' (Fin.last k) = e (Fin.last k) := by
      dsimp only [e']
      rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, Nat.sub_zero]
      intro i _; exact Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm
    have ha_pos : ∀ j : Fin k, 1 ≤ a j := fun j ↦ by
      have := hle (Fin.castSucc j)
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j] at this
      · simpa [a] using this
      · intro i _ hij; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij.symm)
      · intro hni; exfalso; exact hni (by simp)
    rw [he'_last]
    by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j
    · rw [dite_eq_left hv]
      set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hv.1
      have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hv.1 hv.2
      by_cases hlast : lam.rowLen (k - 1) = m
      · have hpos' : ∀ j : Fin k, 1 ≤ a' j := fun j ↦ by
          have hj : a ⟨k - 1, hkm⟩ ≤ a j :=
            hv.1 (show j.1 ≤ k - 1 by have := j.isLt; omega)
          have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
          rw [ha'_val]; omega
        have hv' : Antitone (fun j : Fin k ↦ a' j) ∧ ∀ j : Fin k, 1 ≤ a' j :=
          ⟨fun j₁ j₂ hj ↦ by
            dsimp only; rw [ha'_val, ha'_val]; exact Nat.sub_le_sub_right (hv.1 hj) 1, hpos'⟩
        rw [ite_eq_left ⟨hlen, hlast⟩, dite_eq_left hv']
        have hdiag : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j) hv'.1 = rowDecrement lam := by
          refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_rowDecrement]
          by_cases hi : i < k
          · rw [rowLen_ofRowLensFin_nat hi, rowLen_ofRowLensFin_nat hi, ha'_val]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
              YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
        have hmem'' : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j) hv'.1 ∈
            PartitionsOfLenLast k (m - 1) := by
          refine ⟨colLen_zero_ofRowLensFin_of_pos hv'.1 hv'.2, ?_⟩
          rw [hdiag, rowLen_rowDecrement, hlast]
        rw [ite_eq_left hmem'', hdiag]
      · rw [ite_eq_right (fun h ↦ hlast h.2)]
        split_ifs with hv' hm'
        · exfalso; apply hlast
          have hlast' := (mem_partitionsOfLenLast_iff.mp hm').2
          rw [rowLen_ofRowLensFin_nat hkm, ha'_val] at hlast'
          have hk1 := ha_pos ⟨k - 1, hkm⟩
          rw [rowLen_ofRowLensFin_nat hkm]; omega
        · rfl
        · rfl
    · rw [dite_eq_right hv, dite_eq_right]
      rintro ⟨hanti', _⟩
      apply hv
      refine ⟨fun j₁ j₂ hj ↦ ?_, ha_pos⟩
      dsimp only
      have h1 := ha_pos j₁; have h2 := ha_pos j₂
      have := hanti' hj; dsimp only at this; rw [ha'_val, ha'_val] at this; omega
  · rw [ite_eq_right hle, dite_eq_right]
    rintro ⟨_, hpos⟩
    apply hle
    intro s
    cases s using Fin.lastCases with
    | last =>
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i _; exact Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm
    | cast j =>
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simpa [a] using hpos j
      · intro i _ hij; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij.symm)
      · intro hni; exfalso; exact hni (by simp)

/-- Second summand of the $Q_{k, m}$ recursion (Eq. 3.2): for `1 ≤ k` and `1 ≤ m`,
`secondSummandSeries R k m = (y^k p_k)^m * ∑_{i=0}^{k-1} Q_i`. -/
theorem genSeriesLast_secondSummand (R : Type*) [CommRing R] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    secondSummandSeries R k m =
      (MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
        ∑ i ∈ Finset.range k,
          if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0 := by
  have hkm : k - 1 < k := by omega
  ext e
  rw [coeff_secondSummandSeries, yrPow_mul_squareFreeMonomial_eq_monomial, monomial_one_pow,
    MvPowerSeries.coeff_monomial_mul, one_mul]
  dsimp only
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
  by_cases hle : m • yrMonomialExp k k ≤ e
  · rw [ite_eq_left hle, coeff_sum_range_rename_genSeries R hk le_rfl]; dsimp only
    set e' := e - m • yrMonomialExp k k
    set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
    have ha'_val : ∀ j : Fin k, a' j = a j - m := by
      intro j
      dsimp only [a', e', a]
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
        ite_eq_left j.isLt, mul_one]
    have ha_ge : ∀ j : Fin k, m ≤ a j := fun j ↦ by
      have := hle (Fin.castSucc j)
      rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc, ite_eq_left j.isLt,
        mul_one] at this
      simpa [a] using this
    have he_last : m * k ≤ e (Fin.last k) := by
      have := hle (Fin.last k)
      rwa [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_last] at this
    have he'_last : e' (Fin.last k) = e (Fin.last k) - m * k := by
      simp [e', Finsupp.tsub_apply, yrMonomialExp_last]
    rw [he'_last]
    have hequiv : (Antitone (fun j : Fin k ↦ a' j) ∧ ∀ j : Fin k, k - 1 ≤ j.1 → a' j = 0) ↔
        (Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
          a ⟨k - 1, hkm⟩ = m) := by
      constructor
      · rintro ⟨hanti', hzero'⟩
        refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ hm.trans (ha_ge j), ?_⟩
        · dsimp only
          have h1 := ha_ge j₁; have h2 := ha_ge j₂
          have := hanti' hj; dsimp only at this; rw [ha'_val, ha'_val] at this; omega
        · have := hzero' ⟨k - 1, hkm⟩ le_rfl
          have hk_ge := ha_ge ⟨k - 1, hkm⟩
          rw [ha'_val] at this; omega
      · rintro ⟨hanti, _, hlastm⟩
        refine ⟨fun j₁ j₂ hj ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp only; rw [ha'_val, ha'_val]; exact Nat.sub_le_sub_right (hanti hj) m
        · have hjk : j = ⟨k - 1, hkm⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
          rw [ha'_val, hjk, hlastm, Nat.sub_self]
    by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j
    · rw [dite_eq_left hv]
      set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hv.1
      have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hv.1 hv.2
      by_cases hlast : lam.rowLen (k - 1) = m
      · have hlast_a : a ⟨k - 1, hkm⟩ = m := by
          have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
          omega
        have hv' := hequiv.mpr ⟨hv.1, hv.2, hlast_a⟩
        rw [ite_eq_left ⟨hlen, hlast⟩, dite_eq_left hv']
        have hdiag : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j) hv'.1 =
            rowDecrement^[m] lam := by
          refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_iterate_rowDecrement]
          by_cases hi : i < k
          · rw [rowLen_ofRowLensFin_nat hi, rowLen_ofRowLensFin_nat hi, ha'_val]
          · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
              YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi), Nat.zero_sub]
        rw [hdiag, hlast, skewIntervalPoly_rectDiagram_of_mem_partitionsOfLenLast ⟨hlen, hlast⟩,
          Polynomial.coeff_X_pow_mul', ite_eq_left he_last]
      · have nhv' : ¬(Antitone (fun j : Fin k ↦ a' j) ∧ ∀ j : Fin k, k - 1 ≤ j.1 → a' j = 0) :=
          fun h ↦ hlast (by
            have := (hequiv.mp h).2.2
            have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
            omega)
        rw [ite_eq_right (fun h ↦ hlast h.2), dite_eq_right nhv']
    · have nhv' : ¬(Antitone (fun j : Fin k ↦ a' j) ∧ ∀ j : Fin k, k - 1 ≤ j.1 → a' j = 0) :=
        fun h ↦ hv ⟨(hequiv.mp h).1, (hequiv.mp h).2.1⟩
      rw [dite_eq_right hv, dite_eq_right nhv']
  · rw [ite_eq_right hle]
    by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j
    · rw [dite_eq_left hv]
      set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hv.1
      have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hv.1 hv.2
      by_cases hlast : lam.rowLen (k - 1) = m
      · rw [ite_eq_left ⟨hlen, hlast⟩]
        have hmk : ¬(m * k ≤ e (Fin.last k)) := by
          intro hlast_le
          apply hle
          intro s
          cases s using Fin.lastCases with
          | last => simpa [yrMonomialExp_last] using hlast_le
          | cast j =>
            have hj : m ≤ a j := by
              have h1 : a ⟨k - 1, hkm⟩ ≤ a j :=
                hv.1 (show j.1 ≤ k - 1 by have := j.isLt; omega)
              have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
              omega
            rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc, ite_eq_left j.isLt,
              mul_one]
            simpa [a] using hj
        rw [hlast, skewIntervalPoly_rectDiagram_of_mem_partitionsOfLenLast ⟨hlen, hlast⟩,
          Polynomial.coeff_X_pow_mul', ite_eq_right hmk, map_zero]
      · rw [ite_eq_right (fun h ↦ hlast h.2)]
    · rw [dite_eq_right hv]

private theorem antitone_dropRowLensFin {r k : ℕ} {f : Fin k → ℕ} (hf : Antitone f)
    (hrk : r < k) :
    Antitone (fun j : Fin (k - r) ↦
      if j.1 = 0 then f ⟨r, hrk⟩ else f ⟨r + j.1, by have := j.isLt; omega⟩) := by
  intro j₁ j₂ hij
  dsimp only
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exfalso; have : j₁.1 ≤ j₂.1 := hij; omega
  · exact hf (show r ≤ r + j₂.1 by omega)
  · have : j₁.1 ≤ j₂.1 := hij
    exact hf (show r + j₁.1 ≤ r + j₂.1 by omega)

private theorem antitone_sub_const {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (c : ℕ) :
    Antitone (fun j ↦ f j - c) :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (hf hij) c

private theorem coeff_thirdSummand_inner {R : Type*} [CommRing R] {r k m : ℕ}
    (hr : 1 ≤ r) (hrk : r < k) (hm : 2 ≤ m) (e' : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e'
      ((∑ i ∈ Finset.range r,
          if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
        MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))) =
      let a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
      let q := a' ⟨r, hrk⟩
      if h : Antitone (fun j : Fin k ↦ a' j) ∧
          a' ⟨r - 1, by omega⟩ = q ∧
          a' ⟨k - 1, by omega⟩ = m - 1 ∧
          r * q ≤ e' (Fin.last k) then
        let lam' := YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j - q)
          (antitone_sub_const h.1 q)
        let lam'' := YoungDiagram.ofRowLensFin
          (fun j : Fin (k - r) ↦ if j.1 = 0 then q else a' ⟨r + j.1, by have := j.isLt; omega⟩)
          (antitone_dropRowLensFin h.1 hrk)
        algebraMap ℤ R
          ((intervalPoly lam' * intervalPoly lam'').coeff (e' (Fin.last k) - r * q))
      else 0 := by
  classical
  let S_i : MvPowerSeries (Fin (k + 1)) R :=
    ∑ i ∈ Finset.range r,
      if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0
  let QZ : MvPowerSeries (Fin (k + 1)) R :=
    MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))
  change MvPowerSeries.coeff e' (S_i * QZ) = _
  dsimp only
  set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
  set q := a' ⟨r, hrk⟩
  have hS : ∀ u : Fin (k + 1) →₀ ℕ, MvPowerSeries.coeff u S_i ≠ 0 →
      Antitone (fun j : Fin k ↦ u (Fin.castSucc j)) ∧
        ∀ j : Fin k, r - 1 ≤ j.1 → u (Fin.castSucc j) = 0 := by
    intro u hu
    rw [coeff_sum_range_rename_genSeries R hr hrk.le] at hu
    dsimp only at hu
    split_ifs at hu with hvalid
    · simpa [Finsupp.coe_equivFunOnFinite_symm] using hvalid
    · exact absurd rfl hu
  have hQZ : ∀ v : Fin (k + 1) →₀ ℕ, MvPowerSeries.coeff v QZ ≠ 0 →
      ∃ d : Fin (k - r + 1) →₀ ℕ, paramZExpMap k r d = v ∧
        Antitone (fun j : Fin (k - r) ↦ d (Fin.castSucc j)) ∧
        (∀ j : Fin (k - r), 1 ≤ d (Fin.castSucc j)) ∧
        d (Fin.castSucc ⟨k - r - 1, by omega⟩) = m - 1 := by
    intro v hv
    by_cases hex : v ∈ Set.range (paramZExpMap k r)
    · obtain ⟨d, rfl⟩ := hex
      change MvPowerSeries.coeff (paramZExpMap k r d)
        (MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))) ≠ 0 at hv
      rw [coeff_subst_substParamZ_apply R hr hrk.le, coeff_genSeriesLast] at hv
      dsimp only at hv
      split_ifs at hv with hvalid hlast
      · have hlast' := (mem_partitionsOfLenLast_iff.mp hlast).2
        rw [rowLen_ofRowLensFin_nat (by omega : k - r - 1 < k - r),
          Finsupp.coe_equivFunOnFinite_symm] at hlast'
        have hvalid' : Antitone (fun j : Fin (k - r) ↦ d (Fin.castSucc j)) ∧
            ∀ j : Fin (k - r), 1 ≤ d (Fin.castSucc j) := by
          simpa [Finsupp.coe_equivFunOnFinite_symm] using hvalid
        exact ⟨d, rfl, hvalid'.1, hvalid'.2, hlast'⟩
      · exact False.elim (hv rfl)
      · exact False.elim (hv rfl)
    · exfalso; exact hv (coeff_subst_substParamZ_eq_zero R hr hrk.le _ hex)
  by_cases h : Antitone (fun j : Fin k ↦ a' j) ∧
      a' ⟨r - 1, by omega⟩ = q ∧
      a' ⟨k - 1, by omega⟩ = m - 1 ∧
      r * q ≤ e' (Fin.last k)
  · rw [dite_eq_left h, MvPowerSeries.coeff_mul]
    set lam' := YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j - q)
      (antitone_sub_const h.1 q)
    set lam'' := YoungDiagram.ofRowLensFin
      (fun j : Fin (k - r) ↦ if j.1 = 0 then q else a' ⟨r + j.1, by have := j.isLt; omega⟩)
      (antitone_dropRowLensFin h.1 hrk)
    have hq_pos : 1 ≤ q := by
      have hle := @h.1 ⟨r, hrk⟩ ⟨k - 1, by omega⟩ (show r ≤ k - 1 by omega)
      change a' ⟨k - 1, by omega⟩ ≤ q at hle
      have hlast_m := h.2.2.1; omega
    let ux : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ a' j - q
    let dx : Fin (k - r) →₀ ℕ := Finsupp.equivFunOnFinite.symm
      fun j : Fin (k - r) ↦ if j.1 = 0 then q else a' ⟨r + j.1, by have := j.isLt; omega⟩
    let uFn : ℕ → (Fin (k + 1) →₀ ℕ) := fun y₁ ↦
      Finsupp.equivFunOnFinite.symm (Fin.lastCases y₁ fun j : Fin k ↦ ux j)
    let dFn : ℕ → (Fin (k + 1) →₀ ℕ) := fun y₂ ↦
      paramZExpMap k r (Finsupp.equivFunOnFinite.symm
        (Fin.lastCases y₂ fun j : Fin (k - r) ↦ dx j))
    let fPair : ℕ × ℕ → (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) :=
      fun y ↦ (uFn y.1, dFn y.2)
    have hp_match : ∀ p ∈ Finset.antidiagonal e',
        MvPowerSeries.coeff p.1 S_i * MvPowerSeries.coeff p.2 QZ ≠ 0 →
          p ∈ (Finset.antidiagonal (e' (Fin.last k) - r * q)).image fPair := by
      rintro ⟨u, v⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp; dsimp only at hp
      have hu0 : MvPowerSeries.coeff u S_i ≠ 0 := fun hz ↦ hne (by dsimp only; rw [hz, zero_mul])
      have hv0 : MvPowerSeries.coeff v QZ ≠ 0 := fun hz ↦ hne (by dsimp only; rw [hz, mul_zero])
      obtain ⟨hu_anti, hu_zero⟩ := hS u hu0
      obtain ⟨d, rfl, _, _, _⟩ := hQZ v hv0
      have hd0 : d (Fin.castSucc ⟨0, by omega⟩) = q := by
        have hv_r := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, hrk⟩)) hp
        have hu_r : u (Fin.castSucc ⟨r, hrk⟩) = 0 := hu_zero ⟨r, hrk⟩ (by dsimp; omega)
        rw [Finsupp.add_apply, hu_r, zero_add,
          paramZExpMap_castSucc_of_le hrk d le_rfl] at hv_r
        simpa [q, a'] using hv_r
      have hd_cast : ∀ j : Fin (k - r), d (Fin.castSucc j) = dx j := by
        intro j
        by_cases hj : j.1 = 0
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hj', hd0]; simp [dx]
        · have hrjk : r + j.1 < k := by have := j.isLt; omega
          have hv_j := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r + j.1, hrjk⟩)) hp
          have hu_j : u (Fin.castSucc ⟨r + j.1, hrjk⟩) = 0 := hu_zero _ (by dsimp; omega)
          rw [Finsupp.add_apply, hu_j, zero_add,
            paramZExpMap_castSucc_of_gt hrk d (by dsimp; omega)] at hv_j
          have hfin : (⟨(⟨r + j.1, hrjk⟩ : Fin k).1 - r, by omega⟩ : Fin (k - r)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hv_j
          simp [dx, hj, a', hv_j]
      have hu_cast : ∀ j : Fin k, u (Fin.castSucc j) = ux j := by
        intro j
        have hv_j := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc j)) hp
        rw [Finsupp.add_apply] at hv_j
        by_cases hj : j.1 < r
        · rw [paramZExpMap_castSucc_of_le hrk d (by omega), hd0] at hv_j
          dsimp only [ux]; rw [Finsupp.coe_equivFunOnFinite_symm]
          have ha'j : a' j = e' (Fin.castSucc j) := rfl
          rw [ha'j]; omega
        · rw [hu_zero j (by omega)]
          have hqr : a' j ≤ q := @h.1 ⟨r, hrk⟩ j (show r ≤ j.1 by omega)
          dsimp only [ux]; rw [Finsupp.coe_equivFunOnFinite_symm]; omega
      have hy_sum : u (Fin.last k) + d (Fin.last (k - r)) = e' (Fin.last k) - r * q := by
        have hlast := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.last k)) hp
        rw [Finsupp.add_apply, paramZExpMap_last_eq hrk.le, dite_eq_left (by omega), hd0] at hlast
        have hy_le : r * q ≤ e' (Fin.last k) := h.2.2.2; omega
      refine Finset.mem_image.mpr ⟨(u (Fin.last k), d (Fin.last (k - r))),
        Finset.mem_antidiagonal.mpr hy_sum, Prod.ext ?_ ?_⟩
      · ext s; cases s using Fin.lastCases with
        | last => simp [fPair, uFn]
        | cast j => simp [fPair, uFn, hu_cast j]
      · dsimp only [fPair, dFn]; congr 1; ext s; cases s using Fin.lastCases with
        | last => simp
        | cast j => simp [hd_cast j]
    have hfPair_inj : ∀ y₁ ∈ Finset.antidiagonal (e' (Fin.last k) - r * q),
        ∀ y₂ ∈ Finset.antidiagonal (e' (Fin.last k) - r * q),
          fPair y₁ = fPair y₂ → y₁ = y₂ := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      have h1 := congrArg (fun p : (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) ↦ p.1 (Fin.last k)) heq
      have h2 := congrArg (fun p : (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) ↦ p.2 (Fin.last k)) heq
      simp only [fPair, uFn, dFn, Finsupp.coe_equivFunOnFinite_symm,
        Fin.lastCases_last, Fin.lastCases_castSucc, paramZExpMap_last_eq hrk.le,
        dite_eq_left (by omega : 0 < k - r)] at h1 h2
      have hb : b₁ = b₂ := by omega
      exact Prod.ext h1 hb
    have hfPair_mem : ∀ p ∈ (Finset.antidiagonal (e' (Fin.last k) - r * q)).image fPair,
        p ∈ Finset.antidiagonal e' := by
      intro p hp
      obtain ⟨⟨y₁, y₂⟩, hy, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_antidiagonal] at hy ⊢
      ext s; rw [Finsupp.add_apply]
      cases s using Fin.lastCases with
      | last =>
        simp only [fPair, uFn, dFn, Finsupp.coe_equivFunOnFinite_symm,
          Fin.lastCases_last, paramZExpMap_last_eq hrk.le, dite_eq_left (by omega : 0 < k - r),
          Fin.lastCases_castSucc, dx, ite_true]
        have hy_le : r * q ≤ e' (Fin.last k) := h.2.2.2; omega
      | cast j =>
        simp only [fPair, uFn, dFn, Finsupp.coe_equivFunOnFinite_symm,
          Fin.lastCases_castSucc]
        by_cases hj : j.1 < r
        · rw [paramZExpMap_castSucc_of_le hrk _ (by omega)]
          simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_castSucc, ux, dx, ite_true]
          have hqle : q ≤ a' j := @h.1 j ⟨r, hrk⟩ (show j.1 ≤ r by omega)
          have ha'j : a' j = e' (Fin.castSucc j) := rfl
          omega
        · have hux0 : ux j = 0 := by
            dsimp only [ux]; rw [Finsupp.coe_equivFunOnFinite_symm]
            have hle : a' j ≤ q := @h.1 ⟨r, hrk⟩ j (show r ≤ j.1 by omega)
            omega
          rw [hux0, zero_add]
          by_cases hjr : j.1 = r
          · rw [paramZExpMap_castSucc_of_le hrk _ (by omega)]
            simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_castSucc, dx, ite_true]
            exact congrArg a' (Fin.ext hjr.symm)
          · rw [paramZExpMap_castSucc_of_gt hrk _ (by omega)]
            simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.lastCases_castSucc, dx]
            rw [ite_eq_right (by omega)]
            exact congrArg a' (Fin.ext (by dsimp; omega))
    have hsum_sub : (∑ p ∈ Finset.antidiagonal e', MvPowerSeries.coeff p.1 S_i *
          MvPowerSeries.coeff p.2 QZ) =
        ∑ y ∈ Finset.antidiagonal (e' (Fin.last k) - r * q),
          MvPowerSeries.coeff (uFn y.1) S_i * MvPowerSeries.coeff (dFn y.2) QZ := by
      rw [← Finset.sum_subset hfPair_mem fun p hp hni ↦ by
        by_contra hne; exact hni (hp_match p hp hne)]
      exact Finset.sum_image (f := fun p : (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) ↦
        MvPowerSeries.coeff p.1 S_i * MvPowerSeries.coeff p.2 QZ) hfPair_inj
    have hu_val : ∀ y₁ : ℕ, MvPowerSeries.coeff (uFn y₁) S_i =
        algebraMap ℤ R ((intervalPoly lam').coeff y₁) := by
      intro y₁
      rw [coeff_sum_range_rename_genSeries R hr hrk.le]; dsimp only
      have h_u : Antitone (fun j : Fin k ↦ ux j) ∧ ∀ j : Fin k, r - 1 ≤ j.1 → ux j = 0 := by
        refine ⟨fun j₁ j₂ hj ↦ Nat.sub_le_sub_right (h.1 hj) q, fun j hj ↦ ?_⟩
        dsimp only [ux]; rw [Finsupp.coe_equivFunOnFinite_symm]
        have hle_j : a' j ≤ a' ⟨r - 1, by omega⟩ := @h.1 ⟨r - 1, by omega⟩ j hj
        rw [h.2.1] at hle_j; omega
      have ha_eq : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ uFn y₁ (Fin.castSucc j)) =
          ux := by ext j; simp [uFn]
      have hlast_u : uFn y₁ (Fin.last k) = y₁ := by simp [uFn]
      rw [ha_eq, hlast_u, dite_eq_left h_u]
      rfl
    have hd_val : ∀ y₂ : ℕ, MvPowerSeries.coeff (dFn y₂) QZ =
        algebraMap ℤ R ((intervalPoly lam'').coeff y₂) := by
      intro y₂
      dsimp only [dFn, QZ]
      rw [coeff_subst_substParamZ_apply R hr hrk.le, coeff_genSeriesLast]; dsimp only
      have ha_eq : (Finsupp.equivFunOnFinite.symm fun j : Fin (k - r) ↦
          (Finsupp.equivFunOnFinite.symm (Fin.lastCases y₂ fun j : Fin (k - r) ↦ dx j))
            (Fin.castSucc j)) = dx := by ext j; simp
      have hlast_d : (Finsupp.equivFunOnFinite.symm (Fin.lastCases y₂
          fun j : Fin (k - r) ↦ dx j)) (Fin.last (k - r)) = y₂ := by simp
      have hv_d : Antitone (fun j : Fin (k - r) ↦ dx j) ∧ ∀ j : Fin (k - r), 1 ≤ dx j := by
        refine ⟨antitone_dropRowLensFin h.1 hrk, fun j ↦ ?_⟩
        simp only [dx, Finsupp.coe_equivFunOnFinite_symm]
        split_ifs with hj0
        · exact hq_pos
        · have hrjk : r + j.1 < k := by have := j.isLt; omega
          have h_le : a' ⟨k - 1, by omega⟩ ≤ a' ⟨r + j.1, hrjk⟩ :=
            @h.1 ⟨r + j.1, hrjk⟩ ⟨k - 1, by omega⟩ (show r + j.1 ≤ k - 1 by omega)
          have hlast_m := h.2.2.1; omega
      rw [ha_eq, hlast_d, dite_eq_left hv_d]
      have hmem_d : YoungDiagram.ofRowLensFin (fun j : Fin (k - r) ↦ dx j) hv_d.1 ∈
          PartitionsOfLenLast (k - r) (m - 1) := by
        refine ⟨colLen_zero_ofRowLensFin_of_pos hv_d.1 hv_d.2, ?_⟩
        rw [rowLen_ofRowLensFin_nat (by omega : k - r - 1 < k - r)]
        simp only [dx, Finsupp.coe_equivFunOnFinite_symm]
        split_ifs with hkr
        · have hkr' : k - r - 1 = 0 := hkr
          have hkr1 : (⟨k - 1, by omega⟩ : Fin k) = ⟨r, hrk⟩ := Fin.ext (by dsimp; omega)
          rw [← h.2.2.1, hkr1]
        · have hkr' : k - r - 1 ≠ 0 := hkr
          have hfin : (⟨r + (k - r - 1), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          change a' ⟨r + (k - r - 1), _⟩ = m - 1
          rw [hfin, h.2.2.1]
      rw [ite_eq_left hmem_d]
      rfl
    rw [hsum_sub]
    simp_rw [hu_val, hd_val, ← map_mul, ← map_sum, Polynomial.coeff_mul]
    rfl
  · rw [dite_eq_right h, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
    by_contra hne
    rw [Finset.mem_antidiagonal] at hp
    have hu0 : MvPowerSeries.coeff u S_i ≠ 0 := fun hz ↦ hne (by dsimp only; rw [hz, zero_mul])
    have hv0 : MvPowerSeries.coeff v QZ ≠ 0 := fun hz ↦ hne (by dsimp only; rw [hz, mul_zero])
    obtain ⟨hu_anti, hu_zero⟩ := hS u hu0
    obtain ⟨d, rfl, hd_anti, _, hd_last⟩ := hQZ v hv0
    have hd0 : d (Fin.castSucc ⟨0, by omega⟩) = q := by
      have hv_r := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, hrk⟩)) hp
      have hu_r : u (Fin.castSucc ⟨r, hrk⟩) = 0 := hu_zero ⟨r, hrk⟩ (by dsimp; omega)
      rw [Finsupp.add_apply, hu_r, zero_add,
        paramZExpMap_castSucc_of_le hrk d le_rfl] at hv_r
      simpa [q, a'] using hv_r
    apply h
    refine ⟨fun j₁ j₂ hj ↦ ?_, ?_, ?_, ?_⟩
    · dsimp only
      have hp₁ := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc j₁)) hp
      have hp₂ := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc j₂)) hp
      rw [Finsupp.add_apply] at hp₁ hp₂
      by_cases h1 : j₁.1 ≤ r <;> by_cases h2 : j₂.1 ≤ r
      · rw [paramZExpMap_castSucc_of_le hrk d h1] at hp₁
        rw [paramZExpMap_castSucc_of_le hrk d h2] at hp₂
        have := hu_anti hj
        change e' (Fin.castSucc j₂) ≤ e' (Fin.castSucc j₁)
        rw [← hp₁, ← hp₂]; exact Nat.add_le_add_right this _
      · have hj₂ : r < j₂.1 := by omega
        rw [paramZExpMap_castSucc_of_le hrk d h1] at hp₁
        rw [paramZExpMap_castSucc_of_gt hrk d hj₂, hu_zero j₂ (by omega), zero_add] at hp₂
        have hd_le := @hd_anti ⟨0, by omega⟩ ⟨j₂.1 - r, by have := j₂.isLt; omega⟩ (Nat.zero_le _)
        change e' (Fin.castSucc j₂) ≤ e' (Fin.castSucc j₁)
        rw [← hp₁, ← hp₂, hd0]; dsimp only at hd_le; rw [hd0] at hd_le; omega
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · have hj₁ : r < j₁.1 := by omega
        have hj₂ : r < j₂.1 := by omega
        rw [paramZExpMap_castSucc_of_gt hrk d hj₁, hu_zero j₁ (by omega), zero_add] at hp₁
        rw [paramZExpMap_castSucc_of_gt hrk d hj₂, hu_zero j₂ (by omega), zero_add] at hp₂
        have hd_le := @hd_anti ⟨j₁.1 - r, by have := j₁.isLt; omega⟩
          ⟨j₂.1 - r, by have := j₂.isLt; omega⟩ (Nat.sub_le_sub_right hj r)
        change e' (Fin.castSucc j₂) ≤ e' (Fin.castSucc j₁)
        rw [← hp₁, ← hp₂]; exact hd_le
    · have hp_pred := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r - 1, by omega⟩)) hp
      rw [Finsupp.add_apply, hu_zero _ (by dsimp; omega), zero_add,
        paramZExpMap_castSucc_of_le hrk d (by dsimp; omega), hd0] at hp_pred
      simpa [a'] using hp_pred.symm
    · have hp_last := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨k - 1, by omega⟩)) hp
      rw [Finsupp.add_apply, hu_zero _ (by dsimp; omega), zero_add] at hp_last
      by_cases hkr : r = k - 1
      · rw [paramZExpMap_castSucc_of_le hrk d (by dsimp; omega)] at hp_last
        have h0eq : (⟨0, by omega⟩ : Fin (k - r)) = ⟨k - r - 1, by omega⟩ := Fin.ext (by omega)
        rw [h0eq, hd_last] at hp_last; simpa [a'] using hp_last.symm
      · rw [paramZExpMap_castSucc_of_gt hrk d (by dsimp; omega)] at hp_last
        have hfin : (⟨(⟨k - 1, by omega⟩ : Fin k).1 - r, by omega⟩ : Fin (k - r)) =
            ⟨k - r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, hd_last] at hp_last; simpa [a'] using hp_last.symm
    · have hp_y := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.last k)) hp
      rw [Finsupp.add_apply, paramZExpMap_last_eq hrk.le, dite_eq_left (by omega), hd0] at hp_y
      omega

/-- Third summand of the $Q_{k, m}$ recursion (`1 ≤ r < k`, `2 ≤ m`):
`thirdSummandSeries R r k m = (1 - y^r p_r)^{-1} y^r p_k (∑_{i=0}^{r-1} Q_i) Q_{k-r, m-1}(Z_r)`. -/
theorem genSeriesLast_thirdSummand (R : Type*) [CommRing R] {r k m : ℕ}
    (hr : 1 ≤ r) (hrk : r < k) (hm : 2 ≤ m) :
    thirdSummandSeries R r k m =
      invOneSubYRPow R k r *
        (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
          (∑ i ∈ Finset.range r,
            if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
          MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))) := by
  have hkm : k - 1 < k := by omega
  have hrm : r - 1 < k := by omega
  let S_i : MvPowerSeries (Fin (k + 1)) R :=
    ∑ i ∈ Finset.range r,
      if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0
  let QZ : MvPowerSeries (Fin (k + 1)) R :=
    MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))
  let M : MvPowerSeries (Fin (k + 1)) R :=
    MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k * S_i * QZ
  change thirdSummandSeries R r k m = invOneSubYRPow R k r * M
  let yrPkExp : Fin (k + 1) →₀ ℕ :=
    Finsupp.single (Fin.last k) r + ∑ i : Fin k, Finsupp.single (Fin.castSucc i) 1
  have hM_mon : M = MvPowerSeries.monomial yrPkExp 1 * (S_i * QZ) := by
    dsimp only [M]
    rw [mul_assoc (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k) S_i QZ]
    congr 1
    rw [MvPowerSeries.X_def, monomial_one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
      squareFreeMonomial_eq_monomial, MvPowerSeries.monomial_mul_monomial, one_mul]
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    rw [hfilt]
  have hyrPk_cast : ∀ j : Fin k, yrPkExp (Fin.castSucc j) = 1 := fun j ↦ by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add,
      Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij.symm)
    · simp
  have hyrPk_last : yrPkExp (Fin.last k) = r := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply, Finset.sum_eq_zero,
      add_zero]
    intro i _; exact Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm
  have hM_prop : ∀ u : Fin (k + 1) →₀ ℕ, MvPowerSeries.coeff u M ≠ 0 →
      u (Fin.castSucc ⟨r, hrk⟩) = u (Fin.castSucc ⟨r - 1, hrm⟩) := by
    intro u hu
    rw [hM_mon, MvPowerSeries.coeff_monomial_mul, one_mul] at hu
    split_ifs at hu with hle
    · rw [coeff_thirdSummand_inner hr hrk hm] at hu; dsimp only at hu
      split_ifs at hu with h
      · have h1 := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r - 1, hrm⟩))
          (tsub_add_cancel_of_le hle)
        have h2 := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨r, hrk⟩))
          (tsub_add_cancel_of_le hle)
        rw [Finsupp.add_apply, hyrPk_cast] at h1 h2
        have hpred := h.2.1
        simp only [Finsupp.coe_equivFunOnFinite_symm] at hpred
        omega
      · exact absurd rfl hu
    · exact absurd rfl hu
  ext e
  rw [coeff_thirdSummandSeries, coeff_mul_invOneSubYRPow_of_eq R hr hrk hM_prop]
  dsimp only
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
  set s := e (Fin.castSucc ⟨r - 1, hrm⟩) - e (Fin.castSucc ⟨r, hrk⟩)
  rw [hM_mon, MvPowerSeries.coeff_monomial_mul, one_mul]
  let t := a ⟨r - 1, hrm⟩
  have hs_def : s = t - a ⟨r, hrk⟩ := rfl
  by_cases hvalid : Antitone (fun j : Fin k ↦ a j) ∧ (∀ j : Fin k, 1 ≤ a j) ∧
      a ⟨k - 1, hkm⟩ = m ∧ r * t ≤ e (Fin.last k)
  · obtain ⟨hanti, hpos, hlast_a, hy_le⟩ := hvalid
    set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hanti
    have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hanti hpos
    have hlast_lam : lam.rowLen (k - 1) = m := by
      have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
      omega
    have hrow_t : lam.rowLen (r - 1) = t := rowLen_ofRowLensFin_nat hrm
    have hs_le_t : s + 1 ≤ t := by
      have hpos_r := hpos ⟨r, hrk⟩
      have hle_r : a ⟨r, hrk⟩ ≤ t := @hanti ⟨r - 1, hrm⟩ ⟨r, hrk⟩ (show r - 1 ≤ r by omega)
      omega
    have hle_s : s • yrMonomialExp k r ≤ e := by
      intro x; cases x using Fin.lastCases with
      | last =>
        rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_last, mul_comm]
        exact (Nat.mul_le_mul_left r (Nat.le_trans (Nat.le_succ s) hs_le_t)).trans hy_le
      | cast j =>
        rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc]
        split_ifs with hj
        · have hle_jr : t ≤ a j := @hanti j ⟨r - 1, hrm⟩ (show j.1 ≤ r - 1 by omega)
          have haj : a j = e (Fin.castSucc j) := by simp [a]
          omega
        · simp
    have hle_yrPk : yrPkExp ≤ e - s • yrMonomialExp k r := by
      intro x; rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
      cases x using Fin.lastCases with
      | last =>
        rw [hyrPk_last, yrMonomialExp_last]
        have hmul := Nat.mul_le_mul_right r hs_le_t
        rw [add_mul, one_mul, mul_comm t r] at hmul; omega
      | cast j =>
        rw [hyrPk_cast, yrMonomialExp_castSucc]
        have haj : a j = e (Fin.castSucc j) := by simp [a]
        split_ifs with hj
        · have hle_jr : t ≤ a j := @hanti j ⟨r - 1, hrm⟩ (show j.1 ≤ r - 1 by omega)
          omega
        · have hpos_j := hpos j; omega
    rw [dite_eq_left ⟨hanti, hpos⟩, ite_eq_left ⟨hlen, hlast_lam⟩, ite_eq_left hle_s,
      ite_eq_left hle_yrPk, coeff_thirdSummand_inner hr hrk hm]
    dsimp only
    set e' := e - s • yrMonomialExp k r - yrPkExp
    set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
    have ha'_lt : ∀ j : Fin k, j.1 < r → a' j = a j - (s + 1) := by
      intro j hj
      dsimp only [a', e', a]
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul,
        yrMonomialExp_castSucc, ite_eq_left hj, hyrPk_cast, mul_one]
      omega
    have ha'_ge : ∀ j : Fin k, r ≤ j.1 → a' j = a j - 1 := by
      intro j hj
      dsimp only [a', e', a]
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul,
        yrMonomialExp_castSucc, ite_eq_right (Nat.not_lt.mpr hj), hyrPk_cast, mul_zero,
        Nat.sub_zero]
    have hq_eq : a' ⟨r, hrk⟩ = a ⟨r, hrk⟩ - 1 := ha'_ge ⟨r, hrk⟩ le_rfl
    have he'_last : e' (Fin.last k) = e (Fin.last k) - r * (s + 1) := by
      dsimp only [e']
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul,
        yrMonomialExp_last, hyrPk_last]
      rw [mul_add, mul_one, mul_comm s r]; omega
    have hsum_st : s + 1 + (a ⟨r, hrk⟩ - 1) = t := by
      have hpos_r := hpos ⟨r, hrk⟩
      have hle_r : a ⟨r, hrk⟩ ≤ t := @hanti ⟨r - 1, hrm⟩ ⟨r, hrk⟩ (show r - 1 ≤ r by omega)
      omega
    have hanti' : Antitone (fun j : Fin k ↦ a' j) := by
      intro j₁ j₂ hij
      dsimp only
      by_cases h1 : j₁.1 < r <;> by_cases h2 : j₂.1 < r
      · rw [ha'_lt j₁ h1, ha'_lt j₂ h2]; exact Nat.sub_le_sub_right (hanti hij) (s + 1)
      · have hle1 : t ≤ a j₁ := @hanti j₁ ⟨r - 1, hrm⟩ (show j₁.1 ≤ r - 1 by omega)
        have hle2 : a j₂ ≤ a ⟨r, hrk⟩ := @hanti ⟨r, hrk⟩ j₂ (show r ≤ j₂.1 by omega)
        rw [ha'_lt j₁ h1, ha'_ge j₂ (Nat.not_lt.mp h2)]
        omega
      · exfalso; exact h1 (lt_of_le_of_lt hij h2)
      · rw [ha'_ge j₁ (Nat.not_lt.mp h1), ha'_ge j₂ (Nat.not_lt.mp h2)]
        exact Nat.sub_le_sub_right (hanti hij) 1
    have hpred' : a' ⟨r - 1, hrm⟩ = a' ⟨r, hrk⟩ := by
      rw [ha'_lt _ (by dsimp; omega), hq_eq]
      have : a ⟨r - 1, hrm⟩ = t := rfl
      rw [this]; omega
    have hlast' : a' ⟨k - 1, hkm⟩ = m - 1 := by
      rw [ha'_ge _ (by dsimp; omega), hlast_a]
    have hy' : r * a' ⟨r, hrk⟩ ≤ e' (Fin.last k) := by
      rw [hq_eq, he'_last]
      have hmul : r * (s + 1) + r * (a ⟨r, hrk⟩ - 1) = r * t := by
        rw [← mul_add, hsum_st]
      omega
    rw [dite_eq_left ⟨hanti', hpred', hlast', hy'⟩]
    have hrect_le : rectDiagram r (lam.rowLen (r - 1)) ≤ takeRows lam r := by
      rw [YoungDiagram.le_iff_forall_rowLen_le]
      intro i; rw [rowLen_rectDiagram, rowLen_takeRows]
      split_ifs with hi
      · exact lam.rowLen_anti i (r - 1) (by omega)
      · exact Nat.zero_le _
    have hcol_le : (takeRows lam r).colLen 0 ≤ r := by
      rw [colLen_zero_takeRows]; exact min_le_right _ _
    rw [skewIntervalPoly_rectDiagram_left hrect_le hcol_le, mul_assoc,
      Polynomial.coeff_X_pow_mul', hrow_t, ite_eq_left (by rw [mul_comm]; exact hy_le)]
    have hlam' : YoungDiagram.ofRowLensFin (fun j : Fin k ↦ a' j - a' ⟨r, hrk⟩)
        (antitone_sub_const hanti' (a' ⟨r, hrk⟩)) =
        rowDecrement^[t] (takeRows lam r) := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_iterate_rowDecrement, rowLen_takeRows]
      by_cases hi : i < k
      · rw [rowLen_ofRowLensFin_nat hi]
        by_cases hir : i < r
        · have hrl_lam : lam.rowLen i = a ⟨i, hi⟩ := rowLen_ofRowLensFin_nat hi
          rw [ite_eq_left hir, hrl_lam, ha'_lt ⟨i, hi⟩ hir, hq_eq]
          change a ⟨i, hi⟩ - (s + 1) - (a ⟨r, hrk⟩ - 1) = a ⟨i, hi⟩ - t
          omega
        · rw [ite_eq_right hir, Nat.zero_sub]
          have hle_i : a' ⟨i, hi⟩ ≤ a' ⟨r, hrk⟩ :=
            @hanti' ⟨r, hrk⟩ ⟨i, hi⟩ (show r ≤ i by omega)
          change a' ⟨i, hi⟩ - a' ⟨r, hrk⟩ = 0; omega
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le
          (fun j : Fin k ↦ a' j - a' ⟨r, hrk⟩) _ (Nat.not_lt.mp hi)]
        rw [ite_eq_right (by omega : ¬ i < r), Nat.zero_sub]
    have hlam'' : YoungDiagram.ofRowLensFin
        (fun j : Fin (k - r) ↦
          if j.1 = 0 then a' ⟨r, hrk⟩ else a' ⟨r + j.1, by have := j.isLt; omega⟩)
        (antitone_dropRowLensFin hanti' hrk) =
        rowDecrement (dropRows lam r) := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_rowDecrement, rowLen_dropRows]
      by_cases hi : i < k - r
      · have hrl_lam : lam.rowLen (r + i) = a ⟨r + i, by omega⟩ :=
          rowLen_ofRowLensFin_nat (by omega)
        rw [rowLen_ofRowLensFin_nat hi, hrl_lam]
        dsimp only
        split_ifs with hi0
        · rw [hq_eq]; subst hi0; rfl
        · rw [ha'_ge ⟨r + i, by omega⟩ (by dsimp; omega)]
      · have hrl_zero : lam.rowLen (r + i) = 0 :=
          YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
        rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
          hrl_zero, Nat.zero_sub]
    have he_sub : e' (Fin.last k) - r * a' ⟨r, hrk⟩ = e (Fin.last k) - t * r := by
      rw [he'_last, hq_eq]
      have hmul : r * (s + 1) + r * (a ⟨r, hrk⟩ - 1) = t * r := by
        rw [← mul_add, hsum_st, mul_comm]
      omega
    rw [hlam', hlam'', he_sub]
  · have hLHS : (if h : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j then
        let lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) h.1
        if lam ∈ PartitionsOfLenLast k m then
          algebraMap ℤ R
            ((skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
              intervalPoly (rowDecrement (dropRows lam r))).coeff (e (Fin.last k)))
        else 0 else 0) = 0 := by
      by_cases hv : Antitone (fun j : Fin k ↦ a j) ∧ ∀ j : Fin k, 1 ≤ a j
      · rw [dite_eq_left hv]
        set lam := YoungDiagram.ofRowLensFin (fun j ↦ a j) hv.1
        by_cases hlast : lam ∈ PartitionsOfLenLast k m
        · rw [ite_eq_left hlast]
          have hlast_a : a ⟨k - 1, hkm⟩ = m := by
            have := (mem_partitionsOfLenLast_iff.mp hlast).2
            have hrl : lam.rowLen (k - 1) = a ⟨k - 1, hkm⟩ := rowLen_ofRowLensFin_nat hkm
            omega
          have hnot_y : ¬(r * t ≤ e (Fin.last k)) := fun hy ↦ hvalid ⟨hv.1, hv.2, hlast_a, hy⟩
          have hrect_le : rectDiagram r (lam.rowLen (r - 1)) ≤ takeRows lam r := by
            rw [YoungDiagram.le_iff_forall_rowLen_le]
            intro i; rw [rowLen_rectDiagram, rowLen_takeRows]
            split_ifs with hi
            · exact lam.rowLen_anti i (r - 1) (by omega)
            · exact Nat.zero_le _
          have hcol_le : (takeRows lam r).colLen 0 ≤ r := by
            rw [colLen_zero_takeRows]; exact min_le_right _ _
          have hrow_t : lam.rowLen (r - 1) = t := rowLen_ofRowLensFin_nat hrm
          rw [skewIntervalPoly_rectDiagram_left hrect_le hcol_le, mul_assoc,
            Polynomial.coeff_X_pow_mul', hrow_t, ite_eq_right (by rw [mul_comm]; exact hnot_y),
            map_zero]
        · rw [ite_eq_right hlast]
      · rw [dite_eq_right hv]
    rw [hLHS]
    symm
    split_ifs with hle_s hle_yrPk
    · rw [coeff_thirdSummand_inner hr hrk hm]; dsimp only
      split_ifs with hinner
      · exfalso; apply hvalid
        set e' := e - s • yrMonomialExp k r - yrPkExp
        set a' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e' (Fin.castSucc j)
        have ha_lt : ∀ j : Fin k, j.1 < r → a j = a' j + (s + 1) := fun j hj ↦ by
          have hsub1 := hle_s (Fin.castSucc j)
          have hsub2 := hle_yrPk (Fin.castSucc j)
          rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc, ite_eq_left hj,
            mul_one] at hsub1
          rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
            ite_eq_left hj, hyrPk_cast, mul_one] at hsub2
          have hdef : a' j = e (Fin.castSucc j) - s - 1 := by
            dsimp only [a', e']
            rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc, ite_eq_left hj, hyrPk_cast,
              mul_one]
          have haj : a j = e (Fin.castSucc j) := by simp [a]
          omega
        have ha_ge : ∀ j : Fin k, r ≤ j.1 → a j = a' j + 1 := fun j hj ↦ by
          have hsub2 := hle_yrPk (Fin.castSucc j)
          rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
            ite_eq_right (Nat.not_lt.mpr hj), hyrPk_cast, mul_zero, Nat.sub_zero] at hsub2
          have hdef : a' j = e (Fin.castSucc j) - 1 := by
            dsimp only [a', e']
            rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
              ite_eq_right (Nat.not_lt.mpr hj), hyrPk_cast, mul_zero, Nat.sub_zero]
          have haj : a j = e (Fin.castSucc j) := by simp [a]
          omega
        have ha_pred_eq : a' ⟨r, hrk⟩ + (s + 1) = t := by
          have h1 := ha_lt ⟨r - 1, hrm⟩ (by dsimp; omega)
          rw [hinner.2.1] at h1; exact h1.symm
        have hpos_a : ∀ j : Fin k, 1 ≤ a j := fun j ↦ by
          by_cases hj : j.1 < r
          · rw [ha_lt j hj]; omega
          · rw [ha_ge j (Nat.not_lt.mp hj)]; omega
        have hanti_a : Antitone (fun j : Fin k ↦ a j) := by
          intro j₁ j₂ hij
          dsimp only
          by_cases h1 : j₁.1 < r <;> by_cases h2 : j₂.1 < r
          · rw [ha_lt j₁ h1, ha_lt j₂ h2]; exact Nat.add_le_add_right (hinner.1 hij) _
          · have h2' : r ≤ j₂.1 := Nat.not_lt.mp h2
            rw [ha_lt j₁ h1, ha_ge j₂ h2']
            have hle1 : a' ⟨r - 1, hrm⟩ ≤ a' j₁ :=
              @hinner.1 j₁ ⟨r - 1, hrm⟩ (show j₁.1 ≤ r - 1 by omega)
            have hle2 : a' j₂ ≤ a' ⟨r, hrk⟩ :=
              @hinner.1 ⟨r, hrk⟩ j₂ (show r ≤ j₂.1 by omega)
            rw [hinner.2.1] at hle1; omega
          · exfalso; exact h1 (lt_of_le_of_lt hij h2)
          · rw [ha_ge j₁ (Nat.not_lt.mp h1), ha_ge j₂ (Nat.not_lt.mp h2)]
            exact Nat.add_le_add_right (hinner.1 hij) _
        have hlast_a : a ⟨k - 1, hkm⟩ = m := by
          rw [ha_ge ⟨k - 1, hkm⟩ (by dsimp; omega), hinner.2.2.1]; omega
        have hy_a : r * t ≤ e (Fin.last k) := by
          have hy1 := hle_s (Fin.last k)
          have hy2 := hle_yrPk (Fin.last k)
          rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_last] at hy1
          rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_last,
            hyrPk_last] at hy2
          have hy3 := hinner.2.2.2
          have he'_last : e' (Fin.last k) = e (Fin.last k) - s * r - r := by
            dsimp only [e']
            rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul,
              yrMonomialExp_last, hyrPk_last]
          rw [he'_last] at hy3
          rw [← ha_pred_eq, mul_add, mul_add, mul_one, mul_comm r s]; omega
        exact ⟨hanti_a, hpos_a, hlast_a, hy_a⟩
      · rfl
    · rfl
    · rfl

/-- Full generating-series recursion for `genSeriesLast R k m` (`1 ≤ k`, `2 ≤ m`). -/
theorem genSeriesLast_succ (R : Type*) [CommRing R] {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    genSeriesLast R k m =
      squareFreeMonomial R k k * genSeriesLast R k (m - 1) +
        (MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
          (∑ i ∈ Finset.range k,
            if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) +
        ∑ r ∈ Finset.Icc 1 (k - 1),
          invOneSubYRPow R k r *
            (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
              MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))) := by
  have hsplit : genSeriesLast R k m =
      firstSummandSeries R k m + secondSummandSeries R k m +
        ∑ r ∈ Finset.Icc 1 (k - 1), thirdSummandSeries R r k m := by
    ext e
    rw [map_add, map_add, map_sum, coeff_genSeriesLast, coeff_firstSummandSeries,
      coeff_secondSummandSeries]
    simp_rw [coeff_thirdSummandSeries]
    by_cases hv : Antitone (fun j : Fin k ↦
        (Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)) j) ∧
        ∀ j : Fin k, 1 ≤ (Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)) j
    · rw [dite_eq_left hv, dite_eq_left hv, dite_eq_left hv]
      set lam := YoungDiagram.ofRowLensFin _ hv.1
      by_cases hmem : lam ∈ PartitionsOfLenLast k m
      · rw [ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem]
        have h1 : ∀ r ∈ Finset.Icc 1 (k - 1),
            (if h : Antitone (fun j : Fin k ↦
                  (Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)) j) ∧
                  ∀ j : Fin k, 1 ≤ (Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)) j then
              if YoungDiagram.ofRowLensFin _ h.1 ∈ PartitionsOfLenLast k m then
                algebraMap ℤ R
                  ((skewIntervalPoly
                      (rectDiagram r ((YoungDiagram.ofRowLensFin _ h.1).rowLen (r - 1)))
                      (takeRows (YoungDiagram.ofRowLensFin _ h.1) r) *
                    intervalPoly
                      (rowDecrement (dropRows (YoungDiagram.ofRowLensFin _ h.1) r))).coeff
                    (e (Fin.last k)))
              else 0
            else 0) =
            algebraMap ℤ R
              ((skewIntervalPoly (rectDiagram r (lam.rowLen (r - 1))) (takeRows lam r) *
                intervalPoly (rowDecrement (dropRows lam r))).coeff (e (Fin.last k))) := by
          intro r _; rw [dite_eq_left hv, ite_eq_left hmem]
        rw [Finset.sum_congr rfl h1, intervalPoly_eq_rowDecrement_add_sum hk hmem.1,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          map_add, map_add, map_sum]
      · rw [ite_eq_right hmem, ite_eq_right hmem, ite_eq_right hmem, zero_add, zero_add,
          Finset.sum_eq_zero]
        intro r _; rw [dite_eq_left hv, ite_eq_right hmem]
    · rw [dite_eq_right hv, dite_eq_right hv, dite_eq_right hv, zero_add, zero_add,
        Finset.sum_eq_zero]
      intro r _; rw [dite_eq_right hv]
  rw [hsplit, genSeriesLast_firstSummand R hk hm, genSeriesLast_secondSummand R hk (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 := (Finset.mem_Icc.mp hr).1
  have hrk := (Finset.mem_Icc.mp hr).2
  exact genSeriesLast_thirdSummand R hr1 (by omega) hm

end Papers.arxiv_2107_09149
