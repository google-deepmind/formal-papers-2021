module

/- Source paper attribution (adapted work):
   Authors: Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   Title: The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction
   with complex mechanism.
   Source: arXiv:2111.07497 (v1), https://arxiv.org/abs/2111.07497.
   Copyright © 2021 Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07497.ReactionCycleFlux

/-!
# Counterexamples for Compiled Source Statement Discrepancies

Compiling Lean 4 counterexamples on genuine `ChemicalReactionNetwork` and `MassActionKinetics`
carriers illustrating the three mathematical discrepancies documented in
`README.md#formalization-notes`:
1. **Theorem 3.6 (Main Theorem, `main.tex` lines 597–633, proof lines 687–796)**: Hypothesis 2.1
   assumes irreducibility of the mesoscopic CME chain at finite volume `V`, which does not imply
   non-vanishing of the macroscopic cycle-flux denominator `D(Q̂) ≠ 0` as `V → ∞`.
2. **Remark 3.4(2) (`main.tex` line 516) and Lemma 3.5**: literal distinctness of full
   stoichiometric columns (`HasDistinctStoichColumns`, Hypothesis 2.1(ii)) allows distinct
   reactions to share an internal stoichiometric column `Ξ_1^Y = Ξ_2^Y`, causing
   `∑_ℓ (c_ℓ^+ + c_ℓ^-)` to exceed `c.length`.
3. **Mesoscopic rate constant scaling (`main.tex` line 299 vs lines 452 & 483)**: omitting
   `N_A^{n_{±ℓ} - 1}` in the volume-to-mesoscopic conversion (written
   `k_{±ℓ} = \tilde{k}_{±ℓ} V^{n_{±ℓ} - 1}` at line 299, whereas Lemma 3.2 lines 433–441, 452,
   483 and Remark 3.7 lines 652–660 denote the `V`-independent rate constant by `k_{±ℓ}` and divide
   by `(V N_A)^{n_{±ℓ} - 1}`) alters the large-volume limit of `r_{±ℓ} / V` by `N_A^{n_{±ℓ} - 1}`
   whenever `N_A ≠ 1` and `n_{±ℓ} ≠ 1`.

## Main declarations

* `Papers.arxiv_2111_07497.exists_irreducible_cme_with_vanishing_macro_denominator`
* `Papers.arxiv_2111_07497.exists_distinctStoichColumns_counterexample_remarkc`
* `Papers.arxiv_2111_07497.exists_mesoscopicRateLiteral_limit_discrepancy`

## Source correspondence

`main.tex` (`arXiv:2111.07497v1`):
* Section 2.2 (Hypothesis 2.1, line 265; rate constant definition, line 299).
* Section 3 (Remark 3.4, line 516; Lemma 3.5, lines 538–594; Theorem 3.6, lines 597–633, 687–796).

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion and repaired statements.
-/

public section

open Asymptotics Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2111_07497

open ChemicalReactionNetwork

/-! ### 1. Irreducible finite-volume CME with vanishing macroscopic denominator `D(Q̂) = 0` -/

private def degenerateMacroCRN : ChemicalReactionNetwork 2 3 2 where
  reactantX := Matrix.of fun i ℓ ↦ if i = 0 ∧ ℓ = 0 then 1 else 0
  productX := Matrix.of fun i ℓ ↦ if i = 1 ∧ ℓ = 1 then 1 else 0
  reactantY := Matrix.of fun j ℓ ↦ if j.1 = ℓ.1 then 1 else 0
  productY := Matrix.of fun j ℓ ↦ if j.1 = ℓ.1 + 1 then 1 else 0

private def degenerateMacroKinetics : MassActionKinetics degenerateMacroCRN where
  kPos := fun _ ↦ 1
  kNeg := fun _ ↦ 1
  avogadro := 1
  hkPos := fun _ ↦ zero_le_one
  hkNeg := fun _ ↦ zero_le_one
  havogadro := zero_lt_one

private def degState0 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 0 then 1 else 0, (mem_catalyticThreeCycleStates_iff _).mpr (Or.inl rfl)⟩

private def degState1 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 1 then 1 else 0, (mem_catalyticThreeCycleStates_iff _).mpr (Or.inr (Or.inl rfl))⟩

private def degState2 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 2 then 1 else 0, (mem_catalyticThreeCycleStates_iff _).mpr (Or.inr (Or.inr rfl))⟩

private lemma degState_trichotomy (u : catalyticThreeCycleStates) :
    u = degState0 ∨ u = degState1 ∨ u = degState2 := by
  rcases u with ⟨f, hf⟩
  rw [mem_catalyticThreeCycleStates_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma degStep01 :
    (fun j : Fin 3 ↦ (degState1.1 j : ℤ)) =
      (fun j ↦ (degState0.1 j : ℤ)) + degenerateMacroCRN.colY 0 := by
  ext j; fin_cases j <;> decide

private lemma degStep10 :
    (fun j : Fin 3 ↦ (degState0.1 j : ℤ)) =
      (fun j ↦ (degState1.1 j : ℤ)) - degenerateMacroCRN.colY 0 := by
  ext j; fin_cases j <;> decide

private lemma degStep12 :
    (fun j : Fin 3 ↦ (degState2.1 j : ℤ)) =
      (fun j ↦ (degState1.1 j : ℤ)) + degenerateMacroCRN.colY 1 := by
  ext j; fin_cases j <;> decide

private lemma degStep21 :
    (fun j : Fin 3 ↦ (degState1.1 j : ℤ)) =
      (fun j ↦ (degState2.1 j : ℤ)) - degenerateMacroCRN.colY 1 := by
  ext j; fin_cases j <;> decide

private lemma degNoStep02 (ℓ : Fin 2) :
    (fun j : Fin 3 ↦ (degState2.1 j : ℤ)) ≠
      (fun j ↦ (degState0.1 j : ℤ)) + degenerateMacroCRN.colY ℓ ∧
    (fun j : Fin 3 ↦ (degState2.1 j : ℤ)) ≠
      (fun j ↦ (degState0.1 j : ℤ)) - degenerateMacroCRN.colY ℓ := by
  fin_cases ℓ <;> exact ⟨by decide, by decide⟩

private lemma degNoStep20 (ℓ : Fin 2) :
    (fun j : Fin 3 ↦ (degState0.1 j : ℤ)) ≠
      (fun j ↦ (degState2.1 j : ℤ)) + degenerateMacroCRN.colY ℓ ∧
    (fun j : Fin 3 ↦ (degState0.1 j : ℤ)) ≠
      (fun j ↦ (degState2.1 j : ℤ)) - degenerateMacroCRN.colY ℓ := by
  fin_cases ℓ <;> exact ⟨by decide, by decide⟩

/-- **Counterexample for Theorem 3.6 (Section 3 Main Theorem, `main.tex` lines 597–633, 687–796)**:
there exists a single-input/output chemical reaction network on a nonempty, nontrivial finite state
space `S` satisfying internal signed-column uniqueness (`HasDistinctSignedInternalColumns`) with
strictly positive mass-action rate constants, nonnegative concentrations/counts, and
`O(V⁻¹)`-convergent external/internal particle counts such that:
1. For every finite volume `V > 0`, both the unscaled CME generator `cmeGenerator` and the
   scaled CME generator `scaledCMEGenerator` at `(nx V, ny V)` on `S` are irreducible Markov
   generators (satisfying Hypothesis 2.1(i));
2. Yet as `V → ∞`, the macroscopic rate matrix `Q̂` has `Q̂.cycleFluxDenominator = 0`, so the
   quotient formula in Eq. (3.12) divides by zero unless `D(Q̂) ≠ 0` is assumed explicitly. -/
theorem exists_irreducible_cme_with_vanishing_macro_denominator :
    ∃ (crn : ChemicalReactionNetwork 2 3 2) (kin : MassActionKinetics crn)
      (S : Finset (Fin 3 → ℕ)) (nx : ℝ → Fin 2 → ℕ) (ny : ℝ → S → Fin 3 → ℝ)
      (α : Fin 2 → ℝ) (β : S → Fin 3 → ℝ),
      S.Nonempty ∧
      Nontrivial S ∧
      (∀ ℓ, 0 < kin.kPos ℓ ∧ 0 < kin.kNeg ℓ) ∧
      (∀ i, 0 ≤ α i) ∧
      (∀ u j, 0 ≤ β u j) ∧
      (∀ V u j, 0 < V → 0 ≤ ny V u j) ∧
      crn.IsSingleInputOutput ∧
      crn.HasDistinctSignedInternalColumns ∧
      (∀ i, (fun V ↦ (nx V i : ℝ) / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹)) ∧
      (∀ u j, (fun V ↦ ny V u j / (V * kin.avogadro) - β u j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) ∧
      (∀ {V : ℝ}, 0 < V →
        (kin.cmeGenerator S (fun i ↦ (nx V i : ℝ)) V).IsIrreducibleGenerator) ∧
      (∀ {V : ℝ}, 0 < V →
        (kin.scaledCMEGenerator S (fun i ↦ (nx V i : ℝ)) (ny V) V).IsIrreducibleGenerator) ∧
      (kin.macroGenerator S α β).cycleFluxDenominator = 0 := by
  refine ⟨degenerateMacroCRN, degenerateMacroKinetics, catalyticThreeCycleStates,
    fun _ _ ↦ 1, fun V u j ↦ V * (u.1 j : ℝ), 0, fun u j ↦ (u.1 j : ℝ),
    ⟨degState0.1, degState0.2⟩, ⟨⟨degState0, degState1, by decide⟩⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun _ ↦ le_rfl, fun _ _ ↦ Nat.cast_nonneg _,
    fun _ u j hV ↦ mul_nonneg hV.le (Nat.cast_nonneg _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSingleInputOutput_iff]
    refine ⟨fun i ℓ hℓ ↦ ?_, fun i ℓ hℓ ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases ℓ <;> simp_all [degenerateMacroCRN]
  · rw [hasDistinctSignedInternalColumns_iff]
    refine ⟨by decide, fun ℓ₁ ℓ₂ h ↦ ?_, by decide⟩
    fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | rfl | exact absurd h (by decide)
  · intro i
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    have hav : degenerateMacroKinetics.avogadro = 1 := rfl
    rw [hav, mul_one, Pi.zero_apply, sub_zero, Nat.cast_one, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hV), Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hV), one_div,
      one_mul]
  · intro u j
    refine (isBigO_zero (fun V : ℝ ↦ V⁻¹) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    have hav : degenerateMacroKinetics.avogadro = 1 := rfl
    rw [hav, mul_one, mul_div_cancel_left₀ _ hV.ne', sub_self]
  · intro V hV
    have hM := degenerateMacroKinetics.isMarkovGenerator_cmeGenerator
      catalyticThreeCycleStates (fun _ ↦ 1) hV
    have huniq : degenerateMacroCRN.HasDistinctSignedInternalColumns := by
      rw [hasDistinctSignedInternalColumns_iff]
      refine ⟨by decide, fun ℓ₁ ℓ₂ h ↦ ?_, by decide⟩
      fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | rfl | exact absurd h (by decide)
    have h01 : 0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) V degState0 degState1 := by
      rw [degenerateMacroKinetics.cmeGenerator_apply_add_colY huniq _ _ _ degStep01]
      simp only [MassActionKinetics.forwardRate_def, MassActionKinetics.mesoscopicRatePos_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState0,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, one_ne_zero]
      norm_num
      exact zpow_pos hV _
    have h10 : 0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) V degState1 degState0 := by
      rw [degenerateMacroKinetics.cmeGenerator_apply_sub_colY huniq _ _ _ degStep10]
      simp only [MassActionKinetics.backwardRate_def, MassActionKinetics.mesoscopicRateNeg_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState1,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one]
      norm_num
      exact zpow_pos hV _
    have h12 : 0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) V degState1 degState2 := by
      rw [degenerateMacroKinetics.cmeGenerator_apply_add_colY huniq _ _ _ degStep12]
      simp only [MassActionKinetics.forwardRate_def, MassActionKinetics.mesoscopicRatePos_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState1,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
      exact zpow_pos hV _
    have h21 : 0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) V degState2 degState1 := by
      rw [degenerateMacroKinetics.cmeGenerator_apply_sub_colY huniq _ _ _ degStep21]
      simp only [MassActionKinetics.backwardRate_def, MassActionKinetics.mesoscopicRateNeg_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState2,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one]
      norm_num
      exact zpow_pos hV _
    have r01 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) V a b) degState0 degState1 :=
      Relation.ReflTransGen.single ⟨by decide, h01⟩
    have r10 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) V a b) degState1 degState0 :=
      Relation.ReflTransGen.single ⟨by decide, h10⟩
    have r12 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) V a b) degState1 degState2 :=
      Relation.ReflTransGen.single ⟨by decide, h12⟩
    have r21 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.cmeGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) V a b) degState2 degState1 :=
      Relation.ReflTransGen.single ⟨by decide, h21⟩
    refine ⟨hM, fun u v ↦ ?_⟩
    simp only [Nat.cast_one]
    rcases degState_trichotomy u with rfl | rfl | rfl <;>
      rcases degState_trichotomy v with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact r01
    · exact r01.trans r12
    · exact r10
    · exact Relation.ReflTransGen.refl
    · exact r12
    · exact r21.trans r10
    · exact r21
    · exact Relation.ReflTransGen.refl
  · intro V hV
    have hfx : ∀ ℓ : Fin 2,
        0 ≤ fallingProd (fun _ ↦ (1 : ℝ)) (fun i ↦ degenerateMacroCRN.reactantX i ℓ) :=
      fun ℓ ↦ by simpa using fallingProd_natCast_nonneg (fun _ ↦ 1) _
    have hbx : ∀ ℓ : Fin 2,
        0 ≤ fallingProd (fun _ ↦ (1 : ℝ)) (fun i ↦ degenerateMacroCRN.productX i ℓ) :=
      fun ℓ ↦ by simpa using fallingProd_natCast_nonneg (fun _ ↦ 1) _
    have hfy : ∀ (u : catalyticThreeCycleStates) (ℓ : Fin 2),
        0 ≤ fallingProd (fun j ↦ V * (u.1 j : ℝ)) (fun j ↦ degenerateMacroCRN.reactantY j ℓ) :=
      fun u ℓ ↦ by
        rw [fallingProd_def]
        refine Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun a ha ↦ ?_
        have ha0 : a = 0 := by
          have hm : degenerateMacroCRN.reactantY j ℓ ≤ 1 := by
            fin_cases j <;> fin_cases ℓ <;> decide
          have ha' := Finset.mem_range.mp ha
          omega
        subst ha0
        simp only [CharP.cast_eq_zero, sub_zero]
        exact mul_nonneg hV.le (Nat.cast_nonneg _)
    have hby : ∀ (u : catalyticThreeCycleStates) (ℓ : Fin 2),
        0 ≤ fallingProd (fun j ↦ V * (u.1 j : ℝ)) (fun j ↦ degenerateMacroCRN.productY j ℓ) :=
      fun u ℓ ↦ by
        rw [fallingProd_def]
        refine Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun a ha ↦ ?_
        have ha0 : a = 0 := by
          have hm : degenerateMacroCRN.productY j ℓ ≤ 1 := by
            fin_cases j <;> fin_cases ℓ <;> decide
          have ha' := Finset.mem_range.mp ha
          omega
        subst ha0
        simp only [CharP.cast_eq_zero, sub_zero]
        exact mul_nonneg hV.le (Nat.cast_nonneg _)
    have hM := degenerateMacroKinetics.isMarkovGenerator_scaledCMEGenerator_of_fallingProd_nonneg
      catalyticThreeCycleStates hfx hbx hfy hby hV
    have huniq : degenerateMacroCRN.HasDistinctSignedInternalColumns := by
      rw [hasDistinctSignedInternalColumns_iff]
      refine ⟨by decide, fun ℓ₁ ℓ₂ h ↦ ?_, by decide⟩
      fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | rfl | exact absurd h (by decide)
    have h01 : 0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V degState0 degState1 := by
      rw [degenerateMacroKinetics.scaledCMEGenerator_apply_add_colY huniq _ _ _ _ degStep01]
      simp only [MassActionKinetics.forwardRate_def, MassActionKinetics.mesoscopicRatePos_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState0,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, one_ne_zero]
      norm_num
      exact mul_pos (inv_pos.mpr (zpow_pos hV _)) hV
    have h10 : 0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V degState1 degState0 := by
      rw [degenerateMacroKinetics.scaledCMEGenerator_apply_sub_colY huniq _ _ _ _ degStep10]
      simp only [MassActionKinetics.backwardRate_def, MassActionKinetics.mesoscopicRateNeg_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState1,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one]
      norm_num
      exact mul_pos (inv_pos.mpr (zpow_pos hV _)) hV
    have h12 : 0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V degState1 degState2 := by
      rw [degenerateMacroKinetics.scaledCMEGenerator_apply_add_colY huniq _ _ _ _ degStep12]
      simp only [MassActionKinetics.forwardRate_def, MassActionKinetics.mesoscopicRatePos_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState1,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
      exact mul_pos (inv_pos.mpr (zpow_pos hV _)) hV
    have h21 : 0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
        (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V degState2 degState1 := by
      rw [degenerateMacroKinetics.scaledCMEGenerator_apply_sub_colY huniq _ _ _ _ degStep21]
      simp only [MassActionKinetics.backwardRate_def, MassActionKinetics.mesoscopicRateNeg_def,
        degenerateMacroKinetics, degenerateMacroCRN, degState2,
        fallingProd_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.of_apply,
        ↓reduceIte, zero_ne_one]
      norm_num
      exact mul_pos (inv_pos.mpr (zpow_pos hV _)) hV
    have r01 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V a b) degState0 degState1 :=
      Relation.ReflTransGen.single ⟨by decide, h01⟩
    have r10 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V a b) degState1 degState0 :=
      Relation.ReflTransGen.single ⟨by decide, h10⟩
    have r12 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V a b) degState1 degState2 :=
      Relation.ReflTransGen.single ⟨by decide, h12⟩
    have r21 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧
        0 < degenerateMacroKinetics.scaledCMEGenerator catalyticThreeCycleStates
          (fun _ ↦ (1 : ℝ)) (fun u j ↦ V * (u.1 j : ℝ)) V a b) degState2 degState1 :=
      Relation.ReflTransGen.single ⟨by decide, h21⟩
    simp only [Nat.cast_one]
    refine ⟨hM, fun u v ↦ ?_⟩
    rcases degState_trichotomy u with rfl | rfl | rfl <;>
      rcases degState_trichotomy v with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact r01
    · exact r01.trans r12
    · exact r10
    · exact Relation.ReflTransGen.refl
    · exact r12
    · exact r21.trans r10
    · exact r21
    · exact Relation.ReflTransGen.refl
  · set Qhat := degenerateMacroKinetics.macroGenerator catalyticThreeCycleStates
      (0 : Fin 2 → ℝ) (fun u j ↦ (u.1 j : ℝ))
    have huniq : degenerateMacroCRN.HasDistinctSignedInternalColumns := by
      rw [hasDistinctSignedInternalColumns_iff]
      refine ⟨by decide, fun ℓ₁ ℓ₂ h ↦ ?_, by decide⟩
      fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | rfl | exact absurd h (by decide)
    have hrow0 : ∀ v : catalyticThreeCycleStates, Qhat degState0 v = 0 := by
      have hoff01 : Qhat degState0 degState1 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_apply_add_colY huniq _ _ _ degStep01,
          MassActionKinetics.macroForwardRate_def]
        simp [degenerateMacroCRN]
      have hoff02 : Qhat degState0 degState2 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_apply_of_ne _ _ _ (by decide)]
        exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [(degNoStep02 ℓ).1, (degNoStep02 ℓ).2]
      have hdiag0 : Qhat degState0 degState0 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_diag]
        have huniv : (Finset.univ.erase degState0 : Finset catalyticThreeCycleStates) =
            {degState1, degState2} := by
          ext w; rcases degState_trichotomy w with rfl | rfl | rfl <;> decide
        rw [huniv, Finset.sum_pair (by decide)]
        have hoff01' : degenerateMacroKinetics.macroGenerator catalyticThreeCycleStates
            (0 : Fin 2 → ℝ) (fun u j ↦ (u.1 j : ℝ)) degState0 degState1 = 0 := hoff01
        have hoff02' : degenerateMacroKinetics.macroGenerator catalyticThreeCycleStates
            (0 : Fin 2 → ℝ) (fun u j ↦ (u.1 j : ℝ)) degState0 degState2 = 0 := hoff02
        rw [hoff01', hoff02']; ring
      intro v; rcases degState_trichotomy v with rfl | rfl | rfl
      · exact hdiag0
      · exact hoff01
      · exact hoff02
    have hrow2 : ∀ v : catalyticThreeCycleStates, Qhat degState2 v = 0 := by
      have hoff21 : Qhat degState2 degState1 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_apply_sub_colY huniq _ _ _ degStep21,
          MassActionKinetics.macroBackwardRate_def]
        simp [degenerateMacroCRN]
      have hoff20 : Qhat degState2 degState0 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_apply_of_ne _ _ _ (by decide)]
        exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [(degNoStep20 ℓ).1, (degNoStep20 ℓ).2]
      have hdiag2 : Qhat degState2 degState2 = 0 := by
        dsimp only [Qhat]
        rw [degenerateMacroKinetics.macroGenerator_diag]
        have huniv : (Finset.univ.erase degState2 : Finset catalyticThreeCycleStates) =
            {degState0, degState1} := by
          ext w; rcases degState_trichotomy w with rfl | rfl | rfl <;> decide
        rw [huniv, Finset.sum_pair (by decide)]
        have hoff20' : degenerateMacroKinetics.macroGenerator catalyticThreeCycleStates
            (0 : Fin 2 → ℝ) (fun u j ↦ (u.1 j : ℝ)) degState2 degState0 = 0 := hoff20
        have hoff21' : degenerateMacroKinetics.macroGenerator catalyticThreeCycleStates
            (0 : Fin 2 → ℝ) (fun u j ↦ (u.1 j : ℝ)) degState2 degState1 = 0 := hoff21
        rw [hoff20', hoff21']; ring
      intro v; rcases degState_trichotomy v with rfl | rfl | rfl
      · exact hoff20
      · exact hoff21
      · exact hdiag2
    rw [Matrix.cycleFluxDenominator_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.complPrincipalMinor_def]
    rcases degState_trichotomy j with rfl | rfl | rfl
    · let r2 : { x : catalyticThreeCycleStates // x ∉ ({degState0} : Finset _) } :=
        ⟨degState2, by decide⟩
      exact Matrix.det_eq_zero_of_row_eq_zero r2 fun k ↦ hrow2 k.1
    · let r0 : { x : catalyticThreeCycleStates // x ∉ ({degState1} : Finset _) } :=
        ⟨degState0, by decide⟩
      exact Matrix.det_eq_zero_of_row_eq_zero r0 fun k ↦ hrow0 k.1
    · let r0 : { x : catalyticThreeCycleStates // x ∉ ({degState2} : Finset _) } :=
        ⟨degState0, by decide⟩
      exact Matrix.det_eq_zero_of_row_eq_zero r0 fun k ↦ hrow0 k.1

/-! ### 2. Full-matrix column distinctness does not prevent reaction-count overcounting -/

/-- **Counterexample for Remark 3.4(2) (`main.tex` line 516) and Lemma 3.5**:
the two reactions `R₁ : X₁ + Y₁ ⇌ Y₂` and `R₂ : Y₁ ⇌ Y₂` have distinct columns in the full
stoichiometric matrix `Ξ` (`HasDistinctStoichColumns`), yet share the internal column
`Ξ₁^Y = Ξ₂^Y = (-1, 1)ᵀ`. Along the simple 2-cycle `c = [(1, 0), (0, 1)]` of length `2`, the total
reaction count `∑_ℓ (c_ℓ^+ + c_ℓ^-)` equals `4 ≠ 2`. -/
theorem exists_distinctStoichColumns_counterexample_remarkc :
    ∃ (crn : ChemicalReactionNetwork 1 2 2) (S : Finset (Fin 2 → ℕ)) (c : Cycle S),
      crn.IsSingleInputOutput ∧
      crn.HasDistinctStoichColumns ∧
      c.IsSimpleCycle ∧
      crn.IsReactionGraphCycle c ∧
      (∑ ℓ : Fin 2, (crn.forwardCycleCount c ℓ + crn.backwardCycleCount c ℓ)) ≠ c.length := by
  let crn : ChemicalReactionNetwork 1 2 2 :=
    { reactantX := Matrix.of fun _ ℓ ↦ if ℓ = 0 then 1 else 0, productX := 0
      reactantY := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
      productY := Matrix.of fun j _ ↦ if j = 1 then 1 else 0 }
  let u₀ : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
  let u₁ : Fin 2 → ℕ := fun j ↦ if j = 1 then 1 else 0
  let S : Finset (Fin 2 → ℕ) := {u₀, u₁}
  let s₀ : S := ⟨u₀, Finset.mem_insert_self _ _⟩
  let s₁ : S := ⟨u₁, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩
  let c : Cycle S := ([s₀, s₁] : List S)
  refine ⟨crn, S, c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSingleInputOutput_iff]
    refine ⟨fun i ℓ hℓ ↦ ?_, fun i ℓ _ ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases ℓ <;> simp_all [crn]
  · rw [hasDistinctStoichColumns_iff]
    intro ℓ₁ ℓ₂ hcol
    fin_cases ℓ₁ <;> fin_cases ℓ₂ <;>
      first | rfl | exact absurd (congrFun hcol (Sum.inl 0)) (by simp [crn])
  · exact ⟨Cycle.nodup_coe_iff.mpr (by decide),
      (Cycle.nontrivial_coe_nodup_iff (by decide)).mpr (by simp)⟩
  · rw [isReactionGraphCycle_def]
    intro e he
    have hmem : e ∈ [(s₀, s₁), (s₁, s₀)] := by
      simpa [c, Cycle.coe_toMultiset, Cycle.edgeCycle_cons] using he
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨0, Or.inl (by ext j; fin_cases j <;> decide)⟩
    · obtain rfl := List.mem_singleton.mp hrest
      exact ⟨0, Or.inr (by ext j; fin_cases j <;> decide)⟩
  · have hsum : (∑ ℓ : Fin 2, (crn.forwardCycleCount c ℓ + crn.backwardCycleCount c ℓ)) = 4 := by
      decide
    have hlen : c.length = 2 := rfl
    omega

/-! ### 3. Avogadro factor in the mesoscopic rate constant (`main.tex` line 299) -/

/-- **Counterexample for the literal mesoscopic rate constant formula (`main.tex` line 299)**:
for the bimolecular reaction `2 Y₁ ⇌ Y₂` with `k₊ = 1`, `N_A = 2`, and concentration `β = (1, 0)`,
the literal volume-only formula `k₊ / V^{n₊ - 1}` (`mesoscopicRateLiteralPos`, omitting
`N_A^{n₊ - 1}`) yields `lim_{V → ∞} r₊(V N_A β; V) / V = 4`, whereas `macroForwardRate`
(`k₊ N_A β₁²`) equals `2 ≠ 4`. -/
theorem exists_mesoscopicRateLiteral_limit_discrepancy :
    ∃ (crn : ChemicalReactionNetwork 0 2 1) (kin : MassActionKinetics crn) (β : Fin 2 → ℝ),
      0 < kin.kPos 0 ∧
      (∀ j, 0 ≤ β j) ∧
      Tendsto (fun V ↦ kin.mesoscopicRateLiteralPos 0 V *
          fallingProd (fun j ↦ V * kin.avogadro * β j) (fun j ↦ crn.reactantY j 0) / V)
        atTop (𝓝 4) ∧
      kin.macroForwardRate 0 0 β = 2 := by
  let crn : ChemicalReactionNetwork 0 2 1 :=
    { reactantX := 0, productX := 0
      reactantY := Matrix.of fun j _ ↦ if j = 0 then 2 else 0
      productY := Matrix.of fun j _ ↦ if j = 1 then 1 else 0 }
  let kin : MassActionKinetics crn :=
    { kPos := fun _ ↦ 1, kNeg := fun _ ↦ 1, avogadro := 2
      hkPos := fun _ ↦ zero_le_one, hkNeg := fun _ ↦ zero_le_one, havogadro := two_pos }
  let β : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  refine ⟨crn, kin, β, zero_lt_one, fun j ↦ by dsimp [β]; split_ifs <;> norm_num, ?_, ?_⟩
  · have hlim : Tendsto (fun V : ℝ ↦ (4 : ℝ) - 2 / V) atTop (𝓝 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    have hmol : crn.forwardMolecularity 0 = 2 := by
      simp [ChemicalReactionNetwork.forwardMolecularity_def, crn]
    simp only [MassActionKinetics.mesoscopicRateLiteralPos_def, hmol, fallingProd_def,
      Fin.prod_univ_two, Finset.prod_range_succ, Finset.prod_range_zero, crn, kin, β,
      Matrix.of_apply, ↓reduceIte, one_ne_zero]
    norm_num
    field_simp [hV.ne']
    ring
  · simp [MassActionKinetics.macroForwardRate_def, crn, kin, β, Matrix.of_apply]

end Papers.arxiv_2111_07497
