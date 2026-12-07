module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.AntiConcentration
public import Papers.arxiv_2104_10005.StoppedWalk

import Mathlib.Tactic

/-!
# Three-Class Decomposition and Scaling Bounds for the Hard Subcase

This module formalizes the hard subcase (`a₃ ≥ 0.325`, `a₁ + a₂ + a₃ ≤ 1`) of the sharp `3 / 32`
Rademacher tail bound in `arXiv:2104.10005v4` under standard Lean axioms:

- **Three-variable elimination and families**: `hardQ1`–`hardQ8`, `InHardFamilyA`,
  `InHardFamilyA1`, `InHardFamilyA2`, `InHardFamilyA3`, `hardQ_sum_le_cubeProb_ge_one`, and
  `cubeProb_ge_one_eq_hardQ_sum`.
- **Cutoff index and leading-three variance bound**: `firstSmallIdx`, `tailSqSum`, and `eq_first3`.
- **Six structural claims and decomposition**: `claim_firststep`, `claim_kislarge`,
  `claim_higherboundaries`, `claim_otherantichainused`, `claim_whatweconcludefrom`,
  `claim_manysmall`, and `lemma_intothreeclasses`.
- **Residual variance scaling and abstract lower-bound reduction**: `residualStd3`, the ten
  strict normalized parameter and threshold bounds, and `cubeProb_ge_one_of_inHardFamilyA_of_D`.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 4.1.4 (Eq. (18), lines 590–607):
    `hardQ1`–`hardQ8`, `hardQ_sum_le_cubeProb_ge_one`, `cubeProb_ge_one_eq_hardQ_sum`,
    `cubeProb_ge_one_of_hardQ_sum_ge`.
  - Lemma 4.1 (lines 613–804): `InHardFamilyA`, `InHardFamilyA1`,
    `InHardFamilyA2`, `InHardFamilyA3`, `eq_first3` (Eq. (26)), `claim_firststep`,
    `claim_kislarge`, `claim_higherboundaries`, `claim_otherantichainused`,
    `claim_whatweconcludefrom`, `claim_manysmall`, and `lemma_intothreeclasses`.
  - Parameter scaling and dynamic-programming reduction (Eqs. (32)–(34), Eq. (36), lines
    809–886): `residualStd3`, `sum_sq_first_three_le_scaling`, `sum_sq_drop3_ge_scaling`,
    `leading_div_residualStd3_lt_A1`, `leading_div_residualStd3_lt_A`,
    `threshold1_div_residualStd3_lt`–`threshold8_div_residualStd3_lt`,
    `hardQ_lower_bounds_of_D_A1`, `hardQ_lower_bounds_of_D_A`, and
    `cubeProb_ge_one_of_inHardFamilyA_of_D`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Three-Variable Residual Tail Probabilities and Hard Subcase Families -/

/-- First residual two-sided tail probability `Pr[|Y| ≥ 1 - a₀ - a₁ - a₂]`. -/
noncomputable def hardQ1 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ1`. -/
theorem hardQ1_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ1 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ1`. -/
@[simp, grind =]
theorem hardQ1_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ1 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Second residual two-sided tail probability `Pr[|Y| ≥ 1 - a₀ - a₁ + a₂]`. -/
noncomputable def hardQ2 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ2`. -/
theorem hardQ2_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ2 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ2`. -/
@[simp, grind =]
theorem hardQ2_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ2 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Third residual two-sided tail probability `Pr[|Y| ≥ 1 - a₀ + a₁ - a₂]`. -/
noncomputable def hardQ3 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ3`. -/
theorem hardQ3_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ3 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ3`. -/
@[simp, grind =]
theorem hardQ3_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ3 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Fourth residual two-sided tail probability `Pr[|Y| ≥ 1 + a₀ - a₁ - a₂]`. -/
noncomputable def hardQ4 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ4`. -/
theorem hardQ4_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ4 hn = fun a ↦ cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ4`. -/
@[simp, grind =]
theorem hardQ4_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ4 hn a = cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Fifth residual two-sided tail probability `Pr[|Y| ≥ 1 - a₀ + a₁ + a₂]`. -/
noncomputable def hardQ5 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ5`. -/
theorem hardQ5_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ5 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ5`. -/
@[simp, grind =]
theorem hardQ5_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ5 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Sixth residual two-sided tail probability `Pr[|Y| ≥ 1 + a₀ - a₁ + a₂]`. -/
noncomputable def hardQ6 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ6`. -/
theorem hardQ6_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ6 hn = fun a ↦ cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ6`. -/
@[simp, grind =]
theorem hardQ6_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ6 hn a = cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Seventh residual two-sided tail probability `Pr[|Y| ≥ 1 + a₀ + a₁ - a₂]`. -/
noncomputable def hardQ7 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ7`. -/
theorem hardQ7_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ7 hn = fun a ↦ cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ7`. -/
@[simp, grind =]
theorem hardQ7_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ7 hn a = cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Eighth residual two-sided tail probability `Pr[|Y| ≥ 1 + a₀ + a₁ + a₂]`. -/
noncomputable def hardQ8 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 3 a) ω|}

/-- Definitional equality for `hardQ8`. -/
theorem hardQ8_def {n : ℕ} (hn : 3 ≤ n) :
    hardQ8 hn = fun a ↦ cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Evaluation formula for `hardQ8`. -/
@[simp, grind =]
theorem hardQ8_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    hardQ8 hn a = cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 3 a) ω|} := by exact rfl

/-- Three-variable elimination lower bound: `(1 / 16) * (q₁ + ... + q₈) ≤ Pr[X ≥ 1]`. -/
theorem hardQ_sum_le_cubeProb_ge_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    (1 / 16 : ℝ) * (hardQ1 hn a + hardQ2 hn a + hardQ3 hn a + hardQ4 hn a +
      hardQ5 hn a + hardQ6 hn a + hardQ7 hn a + hardQ8 hn a) ≤
      cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  cubeProb_ge_one_elim_three_ge hn a

/-- Exact three-variable elimination identity `Pr[X ≥ 1] = (1 / 16) * (q₁ + ... + q₈)` whenever
`a₀, a₁, a₂ ≥ 0` and `a₀ + a₁ + a₂ < 1`. -/
theorem cubeProb_ge_one_eq_hardQ_sum {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha₀ : 0 ≤ a ⟨0, by omega⟩) (ha₁ : 0 ≤ a ⟨1, by omega⟩) (ha₂ : 0 ≤ a ⟨2, by omega⟩)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1) :
    cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} =
      (1 / 16 : ℝ) * (hardQ1 hn a + hardQ2 hn a + hardQ3 hn a + hardQ4 hn a +
        hardQ5 hn a + hardQ6 hn a + hardQ7 hn a + hardQ8 hn a) :=
  cubeProb_ge_one_elim_three_eq hn a ha₀ ha₁ ha₂ hsum

/-- Reduction of the target `3 / 32` tail bound to `q₁ + ... + q₈ ≥ 3 / 2`. -/
theorem cubeProb_ge_one_of_hardQ_sum_ge {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (hq : (3 / 2 : ℝ) ≤ hardQ1 hn a + hardQ2 hn a + hardQ3 hn a + hardQ4 hn a +
      hardQ5 hn a + hardQ6 hn a + hardQ7 hn a + hardQ8 hn a) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  linarith [hardQ_sum_le_cubeProb_ge_one hn a]

/-- Family `𝒜` of normalized weight vectors `a : Fin n → ℝ` (`n ≥ 4`) with `a₀ + a₁ + a₂ ≤ 1`
and `325 / 1000 ≤ a₂`. -/
def InHardFamilyA {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) : Prop :=
  IsNormalizedWeights a ∧
    a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1 ∧
    (325 / 1000 : ℝ) ≤ a ⟨2, by omega⟩

/-- Definitional equality for `InHardFamilyA`. -/
theorem inHardFamilyA_def {n : ℕ} (hn : 4 ≤ n) :
    InHardFamilyA hn = fun a ↦ IsNormalizedWeights a ∧
      a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1 ∧
      (325 / 1000 : ℝ) ≤ a ⟨2, by omega⟩ := by exact rfl

/-- Characterization of `InHardFamilyA`. -/
theorem inHardFamilyA_iff {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) :
    InHardFamilyA hn a ↔ IsNormalizedWeights a ∧
      a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1 ∧
      (325 / 1000 : ℝ) ≤ a ⟨2, by omega⟩ := Iff.rfl

/-- Subfamily `𝒜₁ ⊆ 𝒜` characterized by `a₃ ≤ 7 / 40` (1-indexed `a₄ ≤ 7 / 40`). -/
def InHardFamilyA1 {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) : Prop :=
  InHardFamilyA hn a ∧ a ⟨3, by omega⟩ ≤ 7 / 40

/-- Definitional equality for `InHardFamilyA1`. -/
theorem inHardFamilyA1_def {n : ℕ} (hn : 4 ≤ n) :
    InHardFamilyA1 hn = fun a ↦ InHardFamilyA hn a ∧ a ⟨3, by omega⟩ ≤ 7 / 40 := by exact rfl

/-- Characterization of `InHardFamilyA1`. -/
theorem inHardFamilyA1_iff {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) :
    InHardFamilyA1 hn a ↔ InHardFamilyA hn a ∧ a ⟨3, by omega⟩ ≤ 7 / 40 := Iff.rfl

/-- Subfamily `𝒜₂ ⊆ 𝒜` characterized by `793 / 1024 ≤ q₁`. -/
def InHardFamilyA2 {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) : Prop :=
  InHardFamilyA hn a ∧ (793 / 1024 : ℝ) ≤ hardQ1 (by omega) a

/-- Definitional equality for `InHardFamilyA2`. -/
theorem inHardFamilyA2_def {n : ℕ} (hn : 4 ≤ n) :
    InHardFamilyA2 hn = fun a ↦ InHardFamilyA hn a ∧ (793 / 1024 : ℝ) ≤ hardQ1 (by omega) a := by
  exact rfl

/-- Characterization of `InHardFamilyA2`. -/
theorem inHardFamilyA2_iff {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) :
    InHardFamilyA2 hn a ↔ InHardFamilyA hn a ∧ (793 / 1024 : ℝ) ≤ hardQ1 (by omega) a := Iff.rfl

/-- Subfamily `𝒜₃ ⊆ 𝒜` characterized by `37 / 128 ≤ q₂` and `37 / 128 ≤ q₃`. -/
def InHardFamilyA3 {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) : Prop :=
  InHardFamilyA hn a ∧
    (37 / 128 : ℝ) ≤ hardQ2 (by omega) a ∧ (37 / 128 : ℝ) ≤ hardQ3 (by omega) a

/-- Definitional equality for `InHardFamilyA3`. -/
theorem inHardFamilyA3_def {n : ℕ} (hn : 4 ≤ n) :
    InHardFamilyA3 hn = fun a ↦ InHardFamilyA hn a ∧
      (37 / 128 : ℝ) ≤ hardQ2 (by omega) a ∧ (37 / 128 : ℝ) ≤ hardQ3 (by omega) a := by exact rfl

/-- Characterization of `InHardFamilyA3`. -/
theorem inHardFamilyA3_iff {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ) :
    InHardFamilyA3 hn a ↔ InHardFamilyA hn a ∧
      (37 / 128 : ℝ) ≤ hardQ2 (by omega) a ∧ (37 / 128 : ℝ) ≤ hardQ3 (by omega) a := Iff.rfl

/-- Any normalized vector with `3 ≤ n` and `a₀ + a₁ + a₂ ≤ 1` automatically satisfies `4 ≤ n`. -/
theorem four_le_of_sum_first_three_le_one {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1) : 4 ≤ n := by
  by_contra hlt
  have hn3 : n = 3 := by omega
  subst hn3
  have hsq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using ha.sum_sq
  have hsum' : a 0 + a 1 + a 2 ≤ 1 := hsum
  nlinarith [ha.pos 0, ha.pos 1, ha.pos 2]

/-- Nonnegativity of `δ = 1 / 3 - a₂` on `InHardFamilyA`. -/
theorem InHardFamilyA.delta_nonneg {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) : 0 ≤ 1 / 3 - a ⟨2, by omega⟩ := by
  have h02 : a ⟨2, by omega⟩ ≤ a ⟨0, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  linarith [hA.2.1]

/-- Strict positivity of `δ = 1 / 3 - a₂` when `a₀ + a₁ + a₂ < 1`. -/
theorem InHardFamilyA.delta_pos {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1) :
    0 < 1 / 3 - a ⟨2, by omega⟩ := by
  have h02 : a ⟨2, by omega⟩ ≤ a ⟨0, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Upper bound `1 / 3 - a₂ ≤ 1 / 120` on `InHardFamilyA`. -/
theorem InHardFamilyA.delta_le {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) : 1 / 3 - a ⟨2, by omega⟩ ≤ 1 / 120 := by
  linarith [hA.2.2]

/-- Upper bound `1 - a₀ - a₁ - a₂ ≤ 3 * (1 / 3 - a₂)` on `InHardFamilyA`. -/
theorem InHardFamilyA.one_sub_sum_le_three_delta {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
      3 * (1 / 3 - a ⟨2, by omega⟩) := by
  have h02 : a ⟨2, by omega⟩ ≤ a ⟨0, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Upper bounds on `1 - a₀ - a₁ + a₂` and `1 - a₀ + a₁ - a₂` by `2 / 3 + (1 / 3 - a₂)`. -/
theorem InHardFamilyA.sub_thresholds_le_two_thirds_add_delta {n : ℕ} {hn : 4 ≤ n}
    {a : Fin n → ℝ} (hA : InHardFamilyA hn a) :
    1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
        2 / 3 + (1 / 3 - a ⟨2, by omega⟩) ∧
      1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
        2 / 3 + (1 / 3 - a ⟨2, by omega⟩) := by
  have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  constructor <;> linarith

/-! ### Cutoff Index, Tail Variance, and Leading-Three Bound -/

/-- Zero-indexed cutoff `k₀ = |{i : Fin n | τ ≤ a i}|`. For antitone `a`, `a i ≥ τ` for `i < k₀`
and `a i < τ` for `i ≥ k₀`; this corresponds to `k - 1` where `k` is the 1-indexed first index
with `a_k < τ` (or `n + 1` if none exists). -/
noncomputable def firstSmallIdx {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) : ℕ :=
  have := Classical.decPred fun i : Fin n ↦ τ ≤ a i
  (Finset.univ.filter fun i : Fin n ↦ τ ≤ a i).card

/-- Definitional equality for `firstSmallIdx`. -/
theorem firstSmallIdx_def {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) :
    firstSmallIdx a τ =
      have := Classical.decPred fun i : Fin n ↦ τ ≤ a i
      (Finset.univ.filter fun i : Fin n ↦ τ ≤ a i).card := by exact rfl

/-- Trivial upper bound `firstSmallIdx a τ ≤ n`. -/
theorem firstSmallIdx_le {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) : firstSmallIdx a τ ≤ n := by
  classical
  rw [firstSmallIdx_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

private theorem card_filter_val_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩)
  simpa using hbij

/-- For antitone `a`, every coordinate strictly before `firstSmallIdx a τ` satisfies `τ ≤ a i`. -/
theorem ge_of_lt_firstSmallIdx {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (τ : ℝ) {i : Fin n}
    (hi : i.1 < firstSmallIdx a τ) : τ ≤ a i := by
  classical
  by_contra hlt; push Not at hlt
  have hsub : (Finset.univ.filter fun j : Fin n ↦ τ ≤ a j) ⊆
      Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge; push Not at hge
    linarith [hj.2, ha (Fin.le_def.mpr hge)]
  have hle := Finset.card_le_card hsub
  rw [card_filter_val_lt n i.1 (Nat.le_of_lt i.2)] at hle
  have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ τ ≤ a j).card = firstSmallIdx a τ := by
    rw [firstSmallIdx_def]
  rw [hcard_eq] at hle; omega

/-- For antitone `a`, every coordinate from `firstSmallIdx a τ` onward satisfies `a i < τ`. -/
theorem lt_of_firstSmallIdx_le {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (τ : ℝ) {i : Fin n}
    (hi : firstSmallIdx a τ ≤ i.1) : a i < τ := by
  classical
  by_contra hge; push Not at hge
  have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 + 1) ⊆
      Finset.univ.filter fun j : Fin n ↦ τ ≤ a j := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hge.trans (ha (Fin.le_def.mpr (by omega)))⟩
  have hle := Finset.card_le_card hsub
  rw [card_filter_val_lt n (i.1 + 1) (Nat.succ_le_of_lt i.2)] at hle
  have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ τ ≤ a j).card = firstSmallIdx a τ := by
    rw [firstSmallIdx_def]
  rw [hcard_eq] at hle; omega

/-- Lower bound on `firstSmallIdx a τ` when every coordinate `i < m` satisfies `τ ≤ a i`. -/
theorem le_firstSmallIdx_of_ge {n m : ℕ} (hm : m ≤ n) {a : Fin n → ℝ} (τ : ℝ)
    (h : ∀ i : Fin n, i.1 < m → τ ≤ a i) : m ≤ firstSmallIdx a τ := by
  classical
  rw [firstSmallIdx_def]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) ⊆
      Finset.univ.filter fun i : Fin n ↦ τ ≤ a i := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, h i hi.2⟩
  have hle := Finset.card_le_card hsub
  rwa [card_filter_val_lt n m hm] at hle

/-- Tail variance sum `∑_{i ≥ k₀} a i ^ 2`. -/
def tailSqSum {n : ℕ} (a : Fin n → ℝ) (k₀ : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k₀ ≤ i.1, a i ^ 2

/-- Definitional equality for `tailSqSum`. -/
theorem tailSqSum_def {n : ℕ} (a : Fin n → ℝ) :
    tailSqSum a = fun k₀ ↦ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k₀ ≤ i.1, a i ^ 2 := by
  exact rfl

/-- Evaluation formula for `tailSqSum`. -/
@[simp, grind =]
theorem tailSqSum_apply {n : ℕ} (a : Fin n → ℝ) (k₀ : ℕ) :
    tailSqSum a k₀ = ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k₀ ≤ i.1, a i ^ 2 := by exact rfl

/-- Leading-three variance upper bound: if `a₂ ≤ a₁ ≤ a₀` and `a₀ + a₁ + a₂ ≤ 1`, then
`a₀² + a₁² + a₂² ≤ 1 / 3 + 6 * (1 / 3 - a₂)²`. -/
theorem eq_first3 {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩)
    (h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1) :
    a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 ≤
      1 / 3 + 6 * (1 / 3 - a ⟨2, by omega⟩) ^ 2 := by
  set a0 := a ⟨0, by omega⟩
  set a1 := a ⟨1, by omega⟩
  set a2 := a ⟨2, by omega⟩
  set δ := 1 / 3 - a2 with hδ
  have hid : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 =
      (a0 + a1 + a2 - 2 * a2) ^ 2 + 2 * a2 ^ 2 - 2 * (a0 - a2) * (a1 - a2) := by ring
  have hprod : 0 ≤ (a0 - a2) * (a1 - a2) := mul_nonneg (by linarith) (by linarith)
  have hsq_le : (a0 + a1 + a2 - 2 * a2) ^ 2 ≤ (1 / 3 + 2 * δ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hfinal : (1 / 3 + 2 * δ) ^ 2 + 2 * a2 ^ 2 = 1 / 3 + 6 * δ ^ 2 := by rw [hδ]; ring
  linarith

/-! ### Private Combinatorial and Sum Helpers -/

private theorem cubeProb_partition_three {ι : Type*} [Fintype ι] {A B C : Set (ι → Bool)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ) :
    cubeProb A + cubeProb B + cubeProb C = 1 := by
  rw [← cubeProb_union_disjoint hAB, ← cubeProb_union_disjoint (Disjoint.union_left hAC hBC),
    hcov, cubeProb_univ]

private theorem cubeProb_inter_partition_three {ι : Type*} [Fintype ι]
    {A B C F : Set (ι → Bool)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ) :
    cubeProb F = cubeProb (A ∩ F) + cubeProb (B ∩ F) + cubeProb (C ∩ F) := by
  have h1 : Disjoint (A ∩ F) (B ∩ F) := hAB.mono Set.inter_subset_left Set.inter_subset_left
  have h2 : Disjoint (A ∩ F ∪ B ∩ F) (C ∩ F) :=
    Disjoint.union_left (hAC.mono Set.inter_subset_left Set.inter_subset_left)
      (hBC.mono Set.inter_subset_left Set.inter_subset_left)
  rw [← cubeProb_union_disjoint h1, ← cubeProb_union_disjoint h2]
  congr 1; ext x
  have hx : x ∈ A ∪ B ∪ C := hcov.symm ▸ Set.mem_univ x
  simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢; tauto

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := s ∩ t) fun x _ ↦ hf x]

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))

private theorem sum_sq_filter_lt_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 3), a i ^ 2 =
      a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 := by
  have hset : (Finset.univ.filter fun i : Fin n ↦ i.1 < 3) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]; ring

private theorem sum_sq_Ico_le {n : ℕ} {a : Fin n → ℝ} (hpos : ∀ i, 0 < a i)
    {lo hi hi' : ℕ} (hhi : hi ≤ hi') {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i : Fin n, lo ≤ i.1 → i.1 < hi → a i ≤ B) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lo ≤ i.1 ∧ i.1 < hi), a i ^ 2 ≤
      ((hi' - lo : ℕ) : ℝ) * B ^ 2 := by
  set I := Finset.univ.filter fun i : Fin n ↦ lo ≤ i.1 ∧ i.1 < hi
  have hcard : I.card ≤ hi' - lo := by
    have hsub : I.image Fin.val ⊆ Finset.Ico lo hi' := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi_mem, rfl⟩
      have h' := (Finset.mem_filter.mp hi_mem).2
      exact Finset.mem_Ico.mpr ⟨h'.1, by omega⟩
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective I Fin.val_injective, Nat.card_Ico] at h1
  have hterm : ∀ i ∈ I, a i ^ 2 ≤ B ^ 2 := fun i hi_mem ↦ by
    have h' := (Finset.mem_filter.mp hi_mem).2
    nlinarith [hpos i, hle i h'.1 h'.2]
  have h1 := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard_r : (I.card : ℝ) ≤ ((hi' - lo : ℕ) : ℝ) := by exact_mod_cast hcard
  nlinarith [sq_nonneg B]

private theorem tailSqSum_eq_drop3_filter {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℝ)
    {k₀ : ℕ} (hk₀ : 4 ≤ k₀) :
    tailSqSum a k₀ =
      ∑ j ∈ Finset.univ.filter fun j : Fin (n - 3) ↦ k₀ ≤ 3 + j.1,
        (dropWeights 3 a j) ^ 2 := by
  rw [tailSqSum_apply]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 3, by
      have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨3 + j.1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun i hi ↦ by
      have h1 := (Finset.mem_filter.mp hi).2
      rw [dropWeights_apply]; congr 2; exact Fin.ext (by dsimp only; omega))

private theorem set_add_mem_Ioo_eq {ι : Type*} [Fintype ι] (w : ι → ℝ) (shift τ : ℝ) :
    {z : ι → Bool | cubeRademacherSum w z + shift ∈ Set.Ioo (-τ) τ} =
      {z : ι → Bool | cubeRademacherSum w z ∈ Set.Ioo ((-shift) - τ) ((-shift) + τ)} := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem drop3_keyantichain_ge {n t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (htn : t + 3 ≤ n)
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a) {α : ℝ} (hα : 0 < α)
    (htail : α ≤ ∑ j : Fin k, a ⟨3 + (t - k + j.1), by omega⟩) :
    1 - (Nat.sumLargestChoose k t : ℝ) / 2 ^ t ≤
      cubeProb {ω : Fin (n - 3) → Bool | α ≤ |cubeRademacherSum (dropWeights 3 a) ω|} :=
  cubeProb_abs_ge_of_keyantichain hk0 hkt (by omega : t ≤ n - 3) (b := dropWeights 3 a) hα
    (fun i j hij ↦ by
      simp only [dropWeights_apply]
      exact ha.antitone (Fin.le_def.mpr (by
        simp only [Fin.val_castLE]; exact Nat.add_le_add_left hij 3)))
    (fun i ↦ by rw [dropWeights_apply]; exact ha.pos _)
    (by
      refine htail.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [dropWeights_apply])

/-! ### Structural Claims and Three-Class Decomposition -/

/-- Large-tail variance claim: if `a ∈ 𝒜` with `a₀ + a₁ + a₂ < 1`, `21 * δ ≤ a₃`, and
`450 * δ² ≤ ∑_{i ≥ k₀} aᵢ²` (where `δ = 1 / 3 - a₂`), then `a ∈ 𝒜₂` (in fact `205 / 256 ≤ q₁`). -/
theorem claim_firststep {n : ℕ} (hn : 4 ≤ n) {a : Fin n → ℝ} (hA : InHardFamilyA hn a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1)
    (ha4 : 21 * (1 / 3 - a ⟨2, by omega⟩) ≤ a ⟨3, by omega⟩)
    (htail : 450 * (1 / 3 - a ⟨2, by omega⟩) ^ 2 ≤
      tailSqSum a (firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩))) :
    InHardFamilyA2 hn a := by
  classical
  refine ⟨hA, ?_⟩
  set δ := 1 / 3 - a ⟨2, by omega⟩ with hδ
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ with hτ
  set k₀ := firstSmallIdx a τ
  have hδ_pos : 0 < δ := hA.delta_pos hsum
  have hτ_pos : 0 < τ := by linarith
  have hτ_le : τ ≤ 3 * δ := hA.one_sub_sum_le_three_delta
  have hk₀_ge4 : 4 ≤ k₀ :=
    le_firstSmallIdx_of_ge hn τ fun i hi ↦ by
      have hle : a ⟨3, by omega⟩ ≤ a i := hA.1.antitone (Fin.le_def.mpr (by dsimp only; omega))
      linarith
  set b : Fin (n - 3) → ℝ := dropWeights 3 a with hb
  have hb_pos : ∀ j : Fin (n - 3), 0 < b j := fun j ↦ by
    rw [hb, dropWeights_apply]; exact hA.1.pos _
  set sTail : Finset (Fin (n - 3)) := Finset.univ.filter fun j ↦ k₀ ≤ 3 + j.1
  have hb_tail_lt : ∀ j ∈ sTail, b j < 3 * δ := fun j hj ↦ by
    rw [hb, dropWeights_apply]
    exact lt_of_lt_of_le (lt_of_firstSmallIdx_le hA.1.antitone τ (Finset.mem_filter.mp hj).2) hτ_le
  have h0_not_tail : (⟨0, by omega⟩ : Fin (n - 3)) ∉ sTail := by
    simp only [sTail, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let L : Fin 5 → ℝ := ![225 * δ ^ 2, 45 * δ ^ 2, 45 * δ ^ 2, 45 * δ ^ 2, 45 * δ ^ 2]
  have hL_nonneg : ∀ r : Fin 5, 0 ≤ L r := fun r ↦ by fin_cases r <;> dsimp [L] <;> positivity
  have hLU_sum : ∑ r : Fin 5, (L r + 9 * δ ^ 2) ≤ ∑ j ∈ sTail, b j ^ 2 := by
    rw [Fin.sum_univ_five]; dsimp [L]
    rw [hb, ← tailSqSum_eq_drop3_filter hn a hk₀_ge4]; linarith
  have hw_bound : ∀ j ∈ sTail, 0 ≤ b j ^ 2 ∧ b j ^ 2 ≤ 9 * δ ^ 2 := fun j hj ↦
    ⟨sq_nonneg _, by nlinarith [hb_pos j, hb_tail_lt j hj]⟩
  rcases exists_disjoint_subsets_sum_mem_Icc (by positivity : 0 ≤ 9 * δ ^ 2) hw_bound L
      hL_nonneg hLU_sum with ⟨S, hdisj, hS⟩
  let α : Fin 5 → ℝ := ![9 * δ, 3 * δ, 3 * δ, 3 * δ, 3 * δ]
  have hα_pos : ∀ r : Fin 5, 0 < α r := fun r ↦ by fin_cases r <;> dsimp [α] <;> linarith
  have hα_ge : ∀ r : Fin 5, 3 * δ ≤ α r := fun r ↦ by fin_cases r <;> dsimp [α] <;> linarith
  have hα_le : ∀ r : Fin 5, α r ≤ 9 * δ := fun r ↦ by fin_cases r <;> dsimp [α] <;> linarith
  have hhit : ∀ r : Fin 5, (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (S r)) (α r) := by
    intro r; rw [← cubeProb_blockSuccessEvent b (S r) (α r)]
    by_cases hr0 : r = 0
    · subst hr0
      have hgap : ∀ j ∈ S 0, b j ∈ Set.Ioc 0 ((1 / 3 : ℝ) * (9 * δ)) ∪ Set.Ici (9 * δ) :=
        fun j hj ↦ Or.inl ⟨hb_pos j, by linarith [hb_tail_lt j ((hS 0).1 hj)]⟩
      have hsum0 : (25 / 9 : ℝ) * (9 * δ) ^ 2 ≤ ∑ j ∈ S 0, b j ^ 2 := by
        have := (hS 0).2.1; dsimp [L] at this; linarith
      exact le_trans (by norm_num) (lemma_hittingprob_gap_block (by norm_num : (1 : ℝ) < 25 / 9)
        (by linarith : 0 < 9 * δ) (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1) hgap hsum0)
    · have hαr : α r = 3 * δ := by
        fin_cases r; · exact (hr0 rfl).elim
        all_goals rfl
      have hLr : L r = 45 * δ ^ 2 := by
        fin_cases r; · exact (hr0 rfl).elim
        all_goals rfl
      have hsum_r : (5 : ℝ) * (3 * δ) ^ 2 ≤ ∑ j ∈ S r, b j ^ 2 := by
        have := (hS r).2.1; rw [hLr] at this; linarith
      rw [hαr]
      exact le_trans (by norm_num) (lemma_hittingprob_block (fun j _ ↦ hb_pos j)
        (by norm_num : (1 : ℝ) < 5) (by linarith : 0 < 3 * δ) hsum_r)
  have hhit_le_one : ∀ r : Fin 5, stoppedSuccessProb (blockWeights b (S r)) (α r) ≤ 1 := fun r ↦ by
    rw [← cubeProb_blockSuccessEvent b (S r) (α r)]; exact cubeProb_le_one _
  let P₁ : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop := fun R _ ↦
    α 0 ≤ R 0 ∧ ∃ r : Fin 5, r ≠ 0 ∧ α r ≤ R r
  let P₂ : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop := fun R _ ↦
    (∃ r : Fin 5, α r ≤ R r) ∧ ¬ P₁ R 0
  let P₃ : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Prop := fun R _ ↦ ∀ r : Fin 5, R r < α r
  let C₁ : Set (Fin (n - 3) → Bool) := {ω | P₁ (fun r ↦ |blockStoppedR b (S r) (α r) ω|)
    (fun r ↦ blockStoppedRem b (S r) (α r) ω)}
  let C₂ : Set (Fin (n - 3) → Bool) := {ω | P₂ (fun r ↦ |blockStoppedR b (S r) (α r) ω|)
    (fun r ↦ blockStoppedRem b (S r) (α r) ω)}
  let C₃ : Set (Fin (n - 3) → Bool) := {ω | P₃ (fun r ↦ |blockStoppedR b (S r) (α r) ω|)
    (fun r ↦ blockStoppedRem b (S r) (α r) ω)}
  have hC12 : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hC13 : Disjoint C₁ C₃ := Set.disjoint_left.mpr fun _ h1 h3 ↦ not_lt_of_ge h1.1 (h3 0)
  have hC23 : Disjoint C₂ C₃ := Set.disjoint_left.mpr fun _ h2 h3 ↦ by
    rcases h2.1 with ⟨r, hr⟩; exact not_lt_of_ge hr (h3 r)
  have hCcov : C₁ ∪ C₂ ∪ C₃ = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases h1 : ω ∈ C₁
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ∃ r : Fin 5, α r ≤ |blockStoppedR b (S r) (α r) ω|
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · push Not at h2; exact Or.inr h2
  have hprob_C3 : cubeProb C₃ ≤ 1 / 32 := by
    have hset : C₃ = {ω | ∀ r : Fin 5, (if (false : Bool) then
        ω ∈ blockSuccessEvent b (S r) (α r) else ω ∉ blockSuccessEvent b (S r) (α r))} := by
      ext ω; simp only [C₃, P₃, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte,
        mem_blockSuccessEvent, not_le]
    rw [hset, cubeProb_blockSuccess_pattern b hdisj α (fun _ ↦ false)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hprod : ∏ r : Fin 5, (1 - stoppedSuccessProb (blockWeights b (S r)) (α r)) ≤
        ∏ _r : Fin 5, (1 / 2 : ℝ) :=
      prod_le_prod_nonneg (fun r _ ↦ by linarith [hhit_le_one r]) (fun r _ ↦ by linarith [hhit r])
    exact hprod.trans_eq (by norm_num)
  have hprob_C1 : 15 / 32 ≤ cubeProb C₁ := by
    let B : Set (Fin (n - 3) → Bool) := {ω |
      ∀ r : Fin 5, (if (r == 0) then ω ∈ blockSuccessEvent b (S r) (α r)
        else ω ∉ blockSuccessEvent b (S r) (α r))}
    have hdisj_C1B : Disjoint C₁ B := Set.disjoint_left.mpr fun ω h1 hB ↦ by
      rcases h1.2 with ⟨r, hr0, hr⟩
      have hBr := hB r; rw [beq_false_of_ne hr0] at hBr
      exact hBr (mem_blockSuccessEvent.mpr hr)
    have hunion_C1B : C₁ ∪ B = blockSuccessEvent b (S 0) (α 0) := by
      ext ω; simp only [Set.mem_union, C₁, P₁, B, Set.mem_ofPred_eq, mem_blockSuccessEvent]
      constructor
      · rintro (h1 | hB); · exact h1.1
        · simpa using hB 0
      · intro h0
        by_cases hex : ∃ r : Fin 5, r ≠ 0 ∧ α r ≤ |blockStoppedR b (S r) (α r) ω|
        · exact Or.inl ⟨h0, hex⟩
        · push Not at hex; refine Or.inr fun r ↦ ?_
          by_cases hr : r = 0
          · subst hr; simpa using h0
          · rw [beq_false_of_ne hr]; simpa [mem_blockSuccessEvent] using hex r hr
    have hadd : cubeProb C₁ + cubeProb B = stoppedSuccessProb (blockWeights b (S 0)) (α 0) := by
      rw [← cubeProb_union_disjoint hdisj_C1B, hunion_C1B, cubeProb_blockSuccessEvent]
    have hB_eq : cubeProb B =
        stoppedSuccessProb (blockWeights b (S 0)) (α 0) *
          ∏ r : Fin 4, (1 - stoppedSuccessProb (blockWeights b (S r.succ)) (α r.succ)) := by
      rw [cubeProb_blockSuccess_pattern b hdisj α (fun r ↦ r == 0), Fin.prod_univ_succ]
      have h0 : ((0 : Fin 5) == 0) = true := rfl
      simp only [h0, ↓reduceIte]
      congr 1
    have hprod4 : ∏ r : Fin 4, (1 - stoppedSuccessProb (blockWeights b (S r.succ)) (α r.succ)) ≤
        1 / 16 := by
      have h : ∏ r : Fin 4, (1 - stoppedSuccessProb (blockWeights b (S r.succ)) (α r.succ)) ≤
          ∏ _r : Fin 4, (1 / 2 : ℝ) :=
        prod_le_prod_nonneg (fun r _ ↦ by linarith [hhit_le_one r.succ])
          (fun r _ ↦ by linarith [hhit r.succ])
      exact h.trans_eq (by norm_num)
    have hC1_eq : cubeProb C₁ = stoppedSuccessProb (blockWeights b (S 0)) (α 0) *
        (1 - ∏ r : Fin 4, (1 - stoppedSuccessProb (blockWeights b (S r.succ)) (α r.succ))) := by
      linarith
    nlinarith [hhit 0]
  have h0_not_U : (⟨0, by omega⟩ : Fin (n - 3)) ∉ Finset.univ.biUnion S := fun hmem ↦ by
    rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hr⟩; exact h0_not_tail ((hS r).1 hr)
  let i₀ : {i : Fin (n - 3) // i ∉ Finset.univ.biUnion S} := ⟨⟨0, by omega⟩, h0_not_U⟩
  have hbi0 : |b i₀.1| = a ⟨3, by omega⟩ := by
    change |dropWeights 3 a ⟨0, by omega⟩| = a ⟨3, by omega⟩
    rw [dropWeights_apply]; exact abs_of_pos (hA.1.pos _)
  have habs_Sr : ∀ r : Fin 5, ∀ j ∈ S r, |b j| ≤ 3 * δ := fun r j hj ↦ by
    rw [abs_of_pos (hb_pos j)]; exact le_of_lt (hb_tail_lt j ((hS r).1 hj))
  let F : Set (Fin (n - 3) → Bool) := {ω | cubeRademacherSum b ω ∈ Set.Ioo (-τ) τ}
  let Out := {i : Fin (n - 3) // i ∉ Finset.univ.biUnion S}
  have hCF1 : cubeProb (C₁ ∩ F) ≤ (1 / 8) * cubeProb C₁ := by
    refine cubeProb_inter_le_of_disjoint_blocks b hdisj α P₁ (Set.Ioo (-τ) τ) (1 / 8) ?_
    intro ω ⟨hR0, r₁, hr1_ne, hRr1⟩
    let w : Fin 5 ⊕ Out → ℝ := Sum.elim (fun r ↦ blockStoppedR b (S r) (α r) ω) (fun i ↦ b i.1)
    let shift := ∑ r : Fin 5, blockStoppedRem b (S r) (α r) ω
    rw [set_add_mem_Ioo_eq w shift τ]
    have hαr1 : α r₁ = 3 * δ := by
      fin_cases r₁; · exact (hr1_ne rfl).elim
      all_goals rfl
    have hR0_le : |blockStoppedR b (S 0) (α 0) ω| ≤ 12 * δ := by
      have hα0 : α 0 = 9 * δ := rfl
      linarith [abs_blockStoppedR_le_add_of_le (hα_pos 0) (habs_Sr 0) ω hR0]
    have hRr1_le : |blockStoppedR b (S r₁) (α r₁) ω| ≤ 6 * δ := by
      linarith [abs_blockStoppedR_le_add_of_le (hα_pos r₁) (habs_Sr r₁) ω hRr1, hαr1]
    have hR0_ge : 9 * δ ≤ |blockStoppedR b (S 0) (α 0) ω| := hR0
    have hRr1_ge : 3 * δ ≤ |blockStoppedR b (S r₁) (α r₁) ω| := hαr1 ▸ hRr1
    refine obs_k3_three_indices (i₁ := Sum.inr i₀) (i₂ := Sum.inl 0) (i₃ := Sum.inl r₁)
      (by simp) (by simp) (by simp [hr1_ne.symm]) hτ_pos ?_ ?_ ?_ ?_ (-shift)
    · simp only [w, Sum.elim_inl]; linarith
    · simp only [w, Sum.elim_inl]; linarith
    · simp only [w, Sum.elim_inr, Sum.elim_inl, hbi0]; linarith
    · simp only [w, Sum.elim_inr, Sum.elim_inl, hbi0]; exact le_trans (by linarith) (le_abs_self _)
  have hCF2 : cubeProb (C₂ ∩ F) ≤ (1 / 4) * cubeProb C₂ := by
    refine cubeProb_inter_le_of_disjoint_blocks b hdisj α P₂ (Set.Ioo (-τ) τ) (1 / 4) ?_
    intro ω hω
    rcases hω.1 with ⟨r, hRr⟩
    let w : Fin 5 ⊕ Out → ℝ := Sum.elim (fun r ↦ blockStoppedR b (S r) (α r) ω) (fun i ↦ b i.1)
    let shift := ∑ r : Fin 5, blockStoppedRem b (S r) (α r) ω
    rw [set_add_mem_Ioo_eq w shift τ]
    have hRr_le : |blockStoppedR b (S r) (α r) ω| ≤ 12 * δ := by
      linarith [abs_blockStoppedR_le_add_of_le (hα_pos r) (habs_Sr r) ω hRr, hα_le r]
    have hRr_ge : 3 * δ ≤ |blockStoppedR b (S r) (α r) ω| := (hα_ge r).trans hRr
    refine obs_k2_two_indices (i₁ := Sum.inr i₀) (i₂ := Sum.inl r) (by simp) hτ_pos ?_ ?_ ?_
      (-shift)
    · simp only [w, Sum.elim_inr, hbi0]; linarith
    · simp only [w, Sum.elim_inl]; linarith
    · simp only [w, Sum.elim_inr, Sum.elim_inl, hbi0]; exact le_trans (by linarith) (le_abs_self _)
  have hCF3 : cubeProb (C₃ ∩ F) ≤ (1 / 2) * cubeProb C₃ := by
    refine cubeProb_inter_le_of_disjoint_blocks b hdisj α P₃ (Set.Ioo (-τ) τ) (1 / 2) ?_
    intro ω _
    let w : Fin 5 ⊕ Out → ℝ := Sum.elim (fun r ↦ blockStoppedR b (S r) (α r) ω) (fun i ↦ b i.1)
    let shift := ∑ r : Fin 5, blockStoppedRem b (S r) (α r) ω
    rw [set_add_mem_Ioo_eq w shift τ]
    let emb : Fin 1 ↪ Fin 5 ⊕ {i : Fin (n - 3) // i ∉ Finset.univ.biUnion S} :=
      ⟨fun _ ↦ Sum.inr i₀, fun j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂⟩
    have h := obs_keyantichain_inj (t := 1) (k := 1) emb (b := w) (α := τ) (fun s hs ↦ by
      have hs_eq : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)
      subst hs_eq
      rw [Fin.sum_univ_one]
      change τ ≤ |b i₀.1|
      rw [hbi0]; linarith) (-shift)
    exact h.trans_eq (by rw [Nat.sumLargestChoose_one_left]; norm_num)
  have hsumC := cubeProb_partition_three hC12 hC13 hC23 hCcov
  have hF_split := cubeProb_inter_partition_three (F := F) hC12 hC13 hC23 hCcov
  have hq1_eq : hardQ1 (by omega) a = 1 - cubeProb F := by
    rw [hardQ1_apply, cubeProb_abs_ge_eq_one_sub_Ioo]
  linarith

/-- Small-tail-variance implies many large weights: if `a ∈ 𝒜`, `a₀ + a₁ + a₂ < 1`, and
`∑_{i ≥ k₀} aᵢ² < 450 * δ²`, then `10 ≤ k₀` (1-indexed `k ≥ 11`). -/
theorem claim_kislarge {n : ℕ} (hn : 4 ≤ n) {a : Fin n → ℝ} (hA : InHardFamilyA hn a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1)
    (htail : tailSqSum a (firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ -
      a ⟨2, by omega⟩)) < 450 * (1 / 3 - a ⟨2, by omega⟩) ^ 2) :
    10 ≤ firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩) := by
  by_contra hlt; push Not at hlt
  set δ := 1 / 3 - a ⟨2, by omega⟩ with hδ
  set k₀ := firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have hδ_pos : 0 < δ := hA.delta_pos hsum
  have hδ_le : δ ≤ 1 / 120 := hA.delta_le
  let I₁ := Finset.univ.filter fun i : Fin n ↦ i.1 < 3
  let I₂ := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1 ∧ i.1 < k₀
  let I₃ := Finset.univ.filter fun i : Fin n ↦ k₀ ≤ i.1
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ I₁ ∪ (I₂ ∪ I₃) := fun i _ ↦ by
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsum_le : ∑ i : Fin n, a i ^ 2 ≤
      (∑ i ∈ I₁, a i ^ 2) + (∑ i ∈ I₂, a i ^ 2) + (∑ i ∈ I₃, a i ^ 2) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun i _ _ ↦ sq_nonneg (a i))
    have h2 := sum_union_le_of_nonneg (s := I₁) (t := I₂ ∪ I₃) (fun i ↦ sq_nonneg (a i))
    have h3 := sum_union_le_of_nonneg (s := I₂) (t := I₃) (fun i ↦ sq_nonneg (a i))
    linarith
  have hI1_le : ∑ i ∈ I₁, a i ^ 2 ≤ 1 / 3 + 6 * δ ^ 2 := by
    rw [sum_sq_filter_lt_three (by omega)]
    exact eq_first3 (by omega) (hA.1.antitone (Fin.mk_le_mk.mpr (by omega)))
      (hA.1.antitone (Fin.mk_le_mk.mpr (by omega))) hA.2.1
  have hI2_le : ∑ i ∈ I₂, a i ^ 2 ≤ 6 * (1 / 3 - δ) ^ 2 := by
    have h := sum_sq_Ico_le hA.1.pos (lo := 3) (hi := k₀) (hi' := 9) (by omega)
      (B := 1 / 3 - δ) (by linarith) fun i hi _ ↦ by
        have : a i ≤ a ⟨2, by omega⟩ := hA.1.antitone (Fin.le_def.mpr (by dsimp only; omega))
        linarith
    simpa using h
  have htot : (1 : ℝ) = ∑ i : Fin n, a i ^ 2 := hA.1.sum_sq.symm
  have hI3_lt : ∑ i ∈ I₃, a i ^ 2 < 450 * δ ^ 2 := htail
  nlinarith

/-- Higher-boundary claim: if `a ∈ 𝒜`, `10 ≤ n` (as ensured by `10 ≤ k₀`), and
`2 / 3 + (1 / 3 - a₂) ≤ a₇ + a₈ + a₉` (1-indexed `a₈ + a₉ + a₁₀`), then `a ∈ 𝒜₃`. -/
theorem claim_higherboundaries {n : ℕ} (hn10 : 10 ≤ n) {a : Fin n → ℝ}
    (hA : InHardFamilyA (by omega) a)
    (h8910 : 2 / 3 + (1 / 3 - a ⟨2, by omega⟩) ≤
      a ⟨7, by omega⟩ + a ⟨8, by omega⟩ + a ⟨9, by omega⟩) :
    InHardFamilyA3 (by omega) a := by
  have hval : (Nat.sumLargestChoose 3 7 : ℝ) / 2 ^ 7 = 91 / 128 := by
    rw [Nat.sumLargestChoose_def]; norm_num [Finset.sum_range_succ, Nat.choose]
  have htail_sum : ∑ j : Fin 3, a ⟨3 + (7 - 3 + j.1), by omega⟩ =
      a ⟨7, by omega⟩ + a ⟨8, by omega⟩ + a ⟨9, by omega⟩ := by
    simp only [Fin.sum_univ_three]; rfl
  refine ⟨hA, ?_, ?_⟩
  · have h := drop3_keyantichain_ge (t := 7) (k := 3) (by omega) (by omega) (by omega) hA.1
      (by linarith [hA.2.1, hA.2.2] :
        0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
      (by rw [htail_sum]; linarith [hA.sub_thresholds_le_two_thirds_add_delta.1])
    rw [hval] at h; rw [hardQ2_apply]; linarith
  · have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
    have h := drop3_keyantichain_ge (t := 7) (k := 3) (by omega) (by omega) (by omega) hA.1
      (by linarith [hA.2.1, hA.2.2] :
        0 < 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
      (by rw [htail_sum]; linarith [hA.sub_thresholds_le_two_thirds_add_delta.2])
    rw [hval] at h; rw [hardQ3_apply]; linarith

/-- Conditioning on three equal signs `D₁ = {ε₄ = ε₆ = ε₇}` and its complement `D₂ = D₁ᶜ`:
if `a ∈ 𝒜`, `a₀ + a₁ + a₂ < 1`, `∑_{i ≥ k₀} aᵢ² < 450 * δ²`, and `3 * δ ≤ a₄ - a₉` (1-indexed
`a₅ - a₁₀ ≥ 3 * δ`), then `a ∈ 𝒜₂` (in fact `25 / 32 ≤ q₁`). -/
theorem claim_otherantichainused {n : ℕ} (hn10 : 10 ≤ n) {a : Fin n → ℝ}
    (hA : InHardFamilyA (by omega) a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1)
    (htail : tailSqSum a (firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ -
      a ⟨2, by omega⟩)) < 450 * (1 / 3 - a ⟨2, by omega⟩) ^ 2)
    (hgap : 3 * (1 / 3 - a ⟨2, by omega⟩) ≤ a ⟨4, by omega⟩ - a ⟨9, by omega⟩) :
    InHardFamilyA2 (by omega) a := by
  classical
  refine ⟨hA, ?_⟩
  set δ := 1 / 3 - a ⟨2, by omega⟩ with hδ
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ with hτ
  have hτ_pos : 0 < τ := by linarith
  have hτ_le : τ ≤ 3 * δ := hA.one_sub_sum_le_three_delta
  have hk10 : 10 ≤ firstSmallIdx a τ := claim_kislarge (by omega) hA hsum htail
  have ha10_ge : τ ≤ a ⟨9, by omega⟩ :=
    ge_of_lt_firstSmallIdx hA.1.antitone τ (by change 9 < firstSmallIdx a τ; omega)
  set b : Fin (n - 3) → ℝ := dropWeights 3 a
  let j0 : Fin (n - 3) := ⟨0, by omega⟩
  let j1 : Fin (n - 3) := ⟨1, by omega⟩
  let j2 : Fin (n - 3) := ⟨2, by omega⟩
  let j3 : Fin (n - 3) := ⟨3, by omega⟩
  let j6 : Fin (n - 3) := ⟨6, by omega⟩
  let s₀ : Finset (Fin (n - 3)) := {j0, j2, j3}
  have hs0_card : s₀.card = 3 := by
    have h02 : j0 ≠ j2 := by simp [j0, j2]
    have h03 : j0 ≠ j3 := by simp [j0, j3]
    have h23 : j2 ≠ j3 := by simp [j2, j3]
    rw [Finset.card_insert_of_notMem (by simp [h02, h03]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hj1_not : j1 ∉ s₀ := by simp [s₀, j0, j1, j2, j3]
  have hj6_not : j6 ∉ s₀ := by simp [s₀, j0, j2, j3, j6]
  let D₁ : Set (Fin (n - 3) → Bool) := {ω | ω j0 = ω j2 ∧ ω j2 = ω j3}
  let F : Set (Fin (n - 3) → Bool) := {ω | cubeRademacherSum b ω ∈ Set.Ioo (-τ) τ}
  let ι' := Option {i : Fin (n - 3) // i ∉ s₀}
  let φ : (ι' → Bool) → (Fin (n - 3) → Bool) := fun z i ↦
    if hi : i ∈ s₀ then z none else z (some ⟨i, hi⟩)
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ by
    ext x
    rcases x with _ | ⟨i, hi⟩
    · have hj0 : j0 ∈ s₀ := by simp [s₀]
      simpa [φ, hj0] using congrFun h j0
    · simpa [φ, hi] using congrFun h i
  have hφ_range : Set.range φ = D₁ := by
    ext ω; constructor
    · rintro ⟨z, rfl⟩
      have h0 : j0 ∈ s₀ := by simp [s₀]
      have h2 : j2 ∈ s₀ := by simp [s₀]
      have h3 : j3 ∈ s₀ := by simp [s₀]
      simp [D₁, φ, h0, h2, h3]
    · intro hω
      refine ⟨fun x ↦ match x with | none => ω j0 | some i => ω i.1, ?_⟩
      ext i; by_cases hi : i ∈ s₀
      · simp only [φ, hi, ↓reduceDIte]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rfl
        · rcases Finset.mem_insert.mp hi' with rfl | hi''
          · exact hω.1
          · rw [Finset.mem_singleton.mp hi'']; exact hω.1.trans hω.2
      · simp [φ, hi]
  let w' : ι' → ℝ := fun x ↦ match x with
    | none => b j0 + b j2 + b j3
    | some i => b i.1
  have hφ_sum : ∀ z : ι' → Bool, cubeRademacherSum b (φ z) = cubeRademacherSum w' z := fun z ↦ by
    rw [cubeRademacherSum_apply, cubeRademacherSum_apply, Fintype.sum_option,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n - 3))) (· ∈ s₀)]
    have h1 : ∑ i ∈ Finset.univ.filter (· ∈ s₀), b i * boolSign (φ z i) =
        w' none * boolSign (z none) := by
      have hfilt : Finset.univ.filter (· ∈ s₀) = s₀ := by ext i; simp
      have h02 : j0 ≠ j2 := by simp [j0, j2]
      have h03 : j0 ≠ j3 := by simp [j0, j3]
      have h23 : j2 ≠ j3 := by simp [j2, j3]
      have h0 : j0 ∈ s₀ := by simp [s₀]
      have h2 : j2 ∈ s₀ := by simp [s₀]
      have h3 : j3 ∈ s₀ := by simp [s₀]
      rw [hfilt, Finset.sum_insert (by simp [h02, h03]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [φ, h0, h2, h3, ↓reduceDIte, w']; ring
    have h2 : ∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ s₀), b i * boolSign (φ z i) =
        ∑ i : {i : Fin (n - 3) // i ∉ s₀}, w' (some i) * boolSign (z (some i)) :=
      Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi ↦ by simp [φ, (Finset.mem_filter.mp hi).2, w'])
    rw [h1, h2]
  have hcard_sub : Fintype.card ι' + 2 = Fintype.card (Fin (n - 3)) := by
    have h1 : Fintype.card s₀ + Fintype.card {i : Fin (n - 3) // i ∉ s₀} =
        Fintype.card (Fin (n - 3)) := by
      simpa using Fintype.card_congr (Equiv.sumCompl (fun i : Fin (n - 3) ↦ i ∈ s₀))
    dsimp only [ι']; rw [Fintype.card_option]
    rw [Fintype.card_coe, hs0_card] at h1; omega
  have hD1_pull : ∀ E : Set (Fin (n - 3) → Bool),
      cubeProb (D₁ ∩ E) = (1 / 4 : ℝ) * cubeProb (φ ⁻¹' E) := fun E ↦ by
    rw [cubeProb_eq_ncard_div, cubeProb_eq_ncard_div]
    have himg : φ '' (φ ⁻¹' E) = D₁ ∩ E := by
      rw [Set.image_preimage_eq_inter_range, hφ_range, Set.inter_comm]
    rw [← himg, Set.ncard_image_of_injective _ hφ_inj, ← hcard_sub, pow_add]
    have hne : (2 : ℝ) ^ Fintype.card ι' ≠ 0 := by positivity
    field_simp [hne]; norm_num
  have hprob_D1 : cubeProb D₁ = 1 / 4 := by
    have h := hD1_pull Set.univ
    rw [Set.inter_univ, Set.preimage_univ, cubeProb_univ, mul_one] at h; exact h
  have hD1F_le : cubeProb (D₁ ∩ F) ≤ 1 / 32 := by
    rw [hD1_pull F]
    have hpre : φ ⁻¹' F = {z : ι' → Bool | cubeRademacherSum w' z ∈ Set.Ioo (0 - τ) (0 + τ)} := by
      ext z; simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, hφ_sum, zero_sub, zero_add]
    rw [hpre]
    have h45 : a ⟨4, by omega⟩ ≤ a ⟨3, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
    have h610 : a ⟨9, by omega⟩ ≤ a ⟨5, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
    have h710 : a ⟨9, by omega⟩ ≤ a ⟨6, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
    have hw0 : |w' none| = a ⟨3, by omega⟩ + a ⟨5, by omega⟩ + a ⟨6, by omega⟩ := by
      simp only [w', b, j0, j2, j3, dropWeights_apply]
      have h3 := hA.1.pos ⟨3, by omega⟩
      have h5 := hA.1.pos ⟨5, by omega⟩
      have h6 := hA.1.pos ⟨6, by omega⟩
      exact abs_of_pos (by linarith)
    have hw1 : |w' (some ⟨j1, hj1_not⟩)| = a ⟨4, by omega⟩ := by
      simp only [w', b, j1, dropWeights_apply]; exact abs_of_pos (hA.1.pos _)
    have hw6 : |w' (some ⟨j6, hj6_not⟩)| = a ⟨9, by omega⟩ := by
      simp only [w', b, j6, dropWeights_apply]; exact abs_of_pos (hA.1.pos _)
    have hk3 := obs_k3_three_indices
      (i₁ := (none : ι')) (i₂ := some ⟨j1, hj1_not⟩) (i₃ := some ⟨j6, hj6_not⟩)
      (by simp) (by simp) (by simp [j1, j6]) hτ_pos
      (by rw [hw6]; exact ha10_ge)
      (by rw [hw1, hw6]; linarith)
      (by rw [hw0, hw1]; linarith)
      (by rw [hw0, hw1, hw6]; exact le_trans (by linarith) (le_abs_self _)) 0
    linarith
  have hD2F_le : cubeProb (D₁ᶜ ∩ F) ≤ (1 / 4) * cubeProb D₁ᶜ := by
    rw [cubeProb_conditioning_finset s₀ᶜ (D₁ᶜ ∩ F), cubeProb_conditioning_finset s₀ᶜ D₁ᶜ,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ cubeProb_nonneg _)
      Integrable.of_finite (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have h0 : j0 ∉ s₀ᶜ := by simp [s₀]
    have h2 : j2 ∉ s₀ᶜ := by simp [s₀]
    have h3 : j3 ∉ s₀ᶜ := by simp [s₀]
    by_cases hv : v ⟨j0, h0⟩ = v ⟨j2, h2⟩ ∧ v ⟨j2, h2⟩ = v ⟨j3, h3⟩
    · refine le_trans (le_of_eq ?_) (mul_nonneg (by norm_num) (cubeProb_nonneg _))
      rw [← cubeProb_empty (s₀ᶜ : Finset (Fin (n - 3)))]; congr 1; ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, D₁,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnot, _⟩; apply hnot
      simp only [h0, h2, h3, ↓reduceDIte]; exact hv
    · refine le_trans (b := (1 / 4 : ℝ) * 1) ?_
        (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num : (0 : ℝ) ≤ 1 / 4))
      swap
      · rw [← cubeProb_univ (s₀ᶜ : Finset (Fin (n - 3)))]; congr 1; ext u
        simp only [Set.mem_univ, Set.mem_ofPred_eq, Set.mem_compl_iff, D₁, true_iff]
        simp only [h0, h2, h3, ↓reduceDIte]; exact hv
      rw [mul_one]
      let c := ∑ i : {i : Fin (n - 3) // i ∉ s₀ᶜ}, b i.1 * boolSign (v i)
      refine (cubeProb_mono (F := {u : (s₀ᶜ : Finset (Fin (n - 3))) → Bool |
        cubeRademacherSum (fun i : (s₀ᶜ : Finset (Fin (n - 3))) ↦ b i.1) u ∈
          Set.Ioo ((-c) - τ) ((-c) + τ)}) fun u hu ↦ ?_).trans ?_
      · have hF : cubeRademacherSum b (fun i ↦ if h : i ∈ s₀ᶜ then u ⟨i, h⟩ else v ⟨i, h⟩) ∈
            Set.Ioo (-τ) τ := by
          have hF' := hu.2
          simp only [F, Set.mem_ofPred_eq] at hF'
          convert hF' using 2; ext i; by_cases hi : i ∈ s₀ᶜ <;> simp [hi]
        have hsum_split :
            cubeRademacherSum b (fun i ↦ if h : i ∈ s₀ᶜ then u ⟨i, h⟩ else v ⟨i, h⟩) =
              cubeRademacherSum (fun i : (s₀ᶜ : Finset (Fin (n - 3))) ↦ b i.1) u + c := by
          rw [cubeRademacherSum_apply, cubeRademacherSum_apply,
            ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n - 3))) (· ∈ s₀ᶜ)]
          congr 1
          · refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
          · refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
        rw [hsum_split] at hF
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hF ⊢
        exact ⟨by linarith, by linarith⟩
      · have hb1 : |b j1| = a ⟨4, by omega⟩ := by
          simp only [b, j1, dropWeights_apply]; exact abs_of_pos (hA.1.pos _)
        have hb6 : |b j6| = a ⟨9, by omega⟩ := by
          simp only [b, j6, dropWeights_apply]; exact abs_of_pos (hA.1.pos _)
        exact obs_k2_two_indices
          (i₁ := (⟨j1, Finset.mem_compl.mpr hj1_not⟩ : (s₀ᶜ : Finset (Fin (n - 3)))))
          (i₂ := (⟨j6, Finset.mem_compl.mpr hj6_not⟩ : (s₀ᶜ : Finset (Fin (n - 3)))))
          (by simp [j1, j6]) hτ_pos
          (by dsimp; rw [hb1]; linarith)
          (by dsimp; rw [hb6]; exact ha10_ge)
          (by dsimp; rw [hb1, hb6]; exact le_trans (by linarith) (le_abs_self _)) (-c)
  have hF_split : cubeProb F = cubeProb (D₁ ∩ F) + cubeProb (D₁ᶜ ∩ F) := by
    rw [← cubeProb_union_disjoint
      (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)]
    congr 1; ext ω; by_cases h : ω ∈ D₁ <;> simp [h]
  have hD2_prob : cubeProb D₁ᶜ = 3 / 4 := by rw [cubeProb_compl, hprob_D1]; norm_num
  have hq1_eq : hardQ1 (by omega) a = 1 - cubeProb F := by
    rw [hardQ1_apply, cubeProb_abs_ge_eq_one_sub_Ioo]
  linarith

/-- Small gap and small `a₇ + a₈ + a₉` force `14 ≤ k₀` (1-indexed `k ≥ 15`). -/
theorem claim_whatweconcludefrom {n : ℕ} (hn10 : 10 ≤ n) {a : Fin n → ℝ}
    (hA : InHardFamilyA (by omega) a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1)
    (htail : tailSqSum a (firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ -
      a ⟨2, by omega⟩)) < 450 * (1 / 3 - a ⟨2, by omega⟩) ^ 2)
    (hgap : a ⟨4, by omega⟩ - a ⟨9, by omega⟩ < 3 * (1 / 3 - a ⟨2, by omega⟩))
    (h8910 : a ⟨7, by omega⟩ + a ⟨8, by omega⟩ + a ⟨9, by omega⟩ <
      2 / 3 + (1 / 3 - a ⟨2, by omega⟩)) :
    14 ≤ firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩) := by
  by_contra hlt; push Not at hlt
  set δ := 1 / 3 - a ⟨2, by omega⟩ with hδ
  set k₀ := firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have hδ_pos : 0 < δ := hA.delta_pos hsum
  have hδ_le : δ ≤ 1 / 120 := hA.delta_le
  have h79 : a ⟨9, by omega⟩ ≤ a ⟨7, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have h89 : a ⟨9, by omega⟩ ≤ a ⟨8, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  have ha9_lt : a ⟨9, by omega⟩ < 2 / 9 + δ / 3 := by linarith
  have ha4_lt : a ⟨4, by omega⟩ < 2 / 9 + 10 / 3 * δ := by linarith
  have ha3_le : a ⟨3, by omega⟩ ≤ 1 / 3 - δ := by
    have : a ⟨3, by omega⟩ ≤ a ⟨2, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  let I₁ := Finset.univ.filter fun i : Fin n ↦ i.1 < 3
  let I₂ := Finset.univ.filter fun i : Fin n ↦ i.1 = 3
  let I₃ := Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1 ∧ i.1 < 9
  let I₄ := Finset.univ.filter fun i : Fin n ↦ 9 ≤ i.1 ∧ i.1 < k₀
  let I₅ := Finset.univ.filter fun i : Fin n ↦ k₀ ≤ i.1
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ I₁ ∪ (I₂ ∪ (I₃ ∪ (I₄ ∪ I₅))) := fun i _ ↦ by
    simp only [I₁, I₂, I₃, I₄, I₅, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsum_le : ∑ i : Fin n, a i ^ 2 ≤
      (∑ i ∈ I₁, a i ^ 2) + (∑ i ∈ I₂, a i ^ 2) + (∑ i ∈ I₃, a i ^ 2) +
        (∑ i ∈ I₄, a i ^ 2) + (∑ i ∈ I₅, a i ^ 2) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun i _ _ ↦ sq_nonneg (a i))
    have h2 := sum_union_le_of_nonneg (s := I₁) (t := I₂ ∪ (I₃ ∪ (I₄ ∪ I₅)))
      (fun i ↦ sq_nonneg (a i))
    have h3 := sum_union_le_of_nonneg (s := I₂) (t := I₃ ∪ (I₄ ∪ I₅)) (fun i ↦ sq_nonneg (a i))
    have h4 := sum_union_le_of_nonneg (s := I₃) (t := I₄ ∪ I₅) (fun i ↦ sq_nonneg (a i))
    have h5 := sum_union_le_of_nonneg (s := I₄) (t := I₅) (fun i ↦ sq_nonneg (a i))
    linarith
  have hI1_le : ∑ i ∈ I₁, a i ^ 2 ≤ 1 / 3 + 6 * δ ^ 2 := by
    rw [sum_sq_filter_lt_three (by omega)]
    exact eq_first3 (by omega) (hA.1.antitone (Fin.mk_le_mk.mpr (by omega)))
      (hA.1.antitone (Fin.mk_le_mk.mpr (by omega))) hA.2.1
  have hI2_le : ∑ i ∈ I₂, a i ^ 2 ≤ (1 / 3 - δ) ^ 2 := by
    have hI2_set : I₂ = {⟨3, by omega⟩} := by
      ext i; simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
    rw [hI2_set, Finset.sum_singleton]; nlinarith [hA.1.pos ⟨3, by omega⟩]
  have hI3_le : ∑ i ∈ I₃, a i ^ 2 ≤ 5 * (2 / 9 + 10 / 3 * δ) ^ 2 := by
    have h := sum_sq_Ico_le hA.1.pos (lo := 4) (hi := 9) (hi' := 9) le_rfl
      (B := 2 / 9 + 10 / 3 * δ) (by linarith) fun i hi _ ↦ by
        have : a i ≤ a ⟨4, by omega⟩ := hA.1.antitone (Fin.le_def.mpr hi)
        linarith
    simpa using h
  have hI4_le : ∑ i ∈ I₄, a i ^ 2 ≤ 4 * (2 / 9 + δ / 3) ^ 2 := by
    have h := sum_sq_Ico_le hA.1.pos (lo := 9) (hi := k₀) (hi' := 13) (by omega)
      (B := 2 / 9 + δ / 3) (by linarith) fun i hi _ ↦ by
        have : a i ≤ a ⟨9, by omega⟩ := hA.1.antitone (Fin.le_def.mpr hi)
        linarith
    simpa using h
  have htot : (1 : ℝ) = ∑ i : Fin n, a i ^ 2 := hA.1.sum_sq.symm
  have hI5_lt : ∑ i ∈ I₅, a i ^ 2 < 450 * δ ^ 2 := htail
  have hpoly : (1 / 3 + 6 * δ ^ 2) + (1 / 3 - δ) ^ 2 + 5 * (2 / 9 + 10 / 3 * δ) ^ 2 +
      4 * (2 / 9 + δ / 3) ^ 2 + 450 * δ ^ 2 = 8 / 9 + 513 * δ ^ 2 + 22 / 3 * δ := by ring
  nlinarith

/-- Many large weights claim: if `a ∈ 𝒜`, `a₀ + a₁ + a₂ < 1`, and `14 ≤ k₀` (1-indexed `k ≥ 15`),
then `a ∈ 𝒜₂` (`793 / 1024 ≤ q₁`). -/
theorem claim_manysmall {n : ℕ} (hn : 4 ≤ n) {a : Fin n → ℝ} (hA : InHardFamilyA hn a)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1)
    (hk : 14 ≤ firstSmallIdx a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩)) :
    InHardFamilyA2 hn a := by
  refine ⟨hA, ?_⟩
  have hn14 : 14 ≤ n := hk.trans (firstSmallIdx_le a _)
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩
  have h := drop3_keyantichain_ge (t := 11) (k := 1) (by omega) (by omega) (by omega) hA.1
    (by linarith : 0 < τ)
    (by
      simp only [Fin.sum_univ_one]
      exact ge_of_lt_firstSmallIdx hA.1.antitone τ (by change 13 < firstSmallIdx a τ; omega))
  have hval : (Nat.sumLargestChoose 1 11 : ℝ) / 2 ^ 11 = 462 / 2048 := by
    rw [Nat.sumLargestChoose_one_left]; norm_num [Nat.choose]
  rw [hval] at h; rw [hardQ1_apply]; linarith

/-- Three-class decomposition of the hard family `𝒜`: every `a ∈ 𝒜` belongs to `𝒜₁ ∪ 𝒜₂ ∪ 𝒜₃`. -/
theorem lemma_intothreeclasses {n : ℕ} (hn : 4 ≤ n) {a : Fin n → ℝ} (hA : InHardFamilyA hn a) :
    InHardFamilyA1 hn a ∨ InHardFamilyA2 hn a ∨ InHardFamilyA3 hn a := by
  by_cases hsum_eq : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ = 1
  · refine Or.inr (Or.inl ⟨hA, ?_⟩)
    rw [hardQ1_apply]
    have huniv : {ω : Fin (n - 3) → Bool |
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) ω|} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [abs_nonneg (cubeRademacherSum (dropWeights 3 a) ω)]
    rw [huniv, cubeProb_univ]; norm_num
  · have hsum_lt : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1 :=
      lt_of_le_of_ne hA.2.1 hsum_eq
    set δ := 1 / 3 - a ⟨2, by omega⟩ with hδ
    by_cases ha4 : a ⟨3, by omega⟩ ≤ 21 * δ
    · exact Or.inl ⟨hA, by linarith [hA.delta_le]⟩
    · push Not at ha4
      set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩
      by_cases htail : 450 * δ ^ 2 ≤ tailSqSum a (firstSmallIdx a τ)
      · exact Or.inr (Or.inl (claim_firststep hn hA hsum_lt (le_of_lt ha4) htail))
      · push Not at htail
        have hk10 : 10 ≤ firstSmallIdx a τ := claim_kislarge hn hA hsum_lt htail
        have hn10 : 10 ≤ n := hk10.trans (firstSmallIdx_le a τ)
        by_cases h8910 : 2 / 3 + δ ≤ a ⟨7, by omega⟩ + a ⟨8, by omega⟩ + a ⟨9, by omega⟩
        · exact Or.inr (Or.inr (claim_higherboundaries hn10 hA h8910))
        · push Not at h8910
          by_cases hgap : 3 * δ ≤ a ⟨4, by omega⟩ - a ⟨9, by omega⟩
          · exact Or.inr (Or.inl (claim_otherantichainused hn10 hA hsum_lt htail hgap))
          · push Not at hgap
            exact Or.inr (Or.inl (claim_manysmall hn hA hsum_lt
              (claim_whatweconcludefrom hn10 hA hsum_lt htail hgap h8910)))

/-! ### Residual Variance Scaling and Abstract Lower-Bound Function Reduction -/

/-- Residual standard deviation `σ₃ = √(∑_{i ≥ 3} aᵢ²)` of `dropWeights 3 a`. -/
noncomputable def residualStd3 {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2)

/-- Definitional equality for `residualStd3`. -/
theorem residualStd3_def {n : ℕ} :
    residualStd3 (n := n) = fun a ↦ Real.sqrt (∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2) := by
  exact rfl

/-- Evaluation formula for `residualStd3`. -/
@[simp, grind =]
theorem residualStd3_apply {n : ℕ} (a : Fin n → ℝ) :
    residualStd3 a = Real.sqrt (∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2) := by exact rfl

/-- Leading-three variance bound `a₀² + a₁² + a₂² ≤ 801 / 2400` on `InHardFamilyA`. -/
theorem sum_sq_first_three_le_scaling {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 ≤ 801 / 2400 := by
  have h1 := eq_first3 (by omega) (hA.1.antitone (Fin.mk_le_mk.mpr (by omega)))
    (hA.1.antitone (Fin.mk_le_mk.mpr (by omega))) hA.2.1
  nlinarith [hA.delta_nonneg, hA.delta_le]

/-- Residual variance lower bound `1599 / 2400 ≤ ∑ i, (dropWeights 3 a i)²` on `InHardFamilyA`. -/
theorem sum_sq_drop3_ge_scaling {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1599 / 2400 : ℝ) ≤ ∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2 := by
  have hsplit := sum_sq_dropWeights 3 (by omega) a
  have htake : ∑ i : Fin 3, (takeWeights 3 (by omega) a i) ^ 2 =
      a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 := by
    simp [Fin.sum_univ_three, takeWeights_apply]
  linarith [hA.1.sum_sq, sum_sq_first_three_le_scaling hA]

/-- Strict positivity of `residualStd3 a` on `InHardFamilyA`. -/
theorem residualStd3_pos {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ} (hA : InHardFamilyA hn a) :
    0 < residualStd3 a := by
  rw [residualStd3_apply]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (sum_sq_drop3_ge_scaling hA))

/-- Squared residual standard deviation equals the residual variance sum. -/
theorem residualStd3_sq {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ} (hA : InHardFamilyA hn a) :
    residualStd3 a ^ 2 = ∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2 := by
  rw [residualStd3_apply]
  exact Real.sq_sqrt (le_trans (by norm_num) (sum_sq_drop3_ge_scaling hA))

private theorem div_residualStd3_lt_of_sq_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) {x M B : ℝ} (hB : 0 < B) (hx : x ≤ M) (hM : 0 ≤ M)
    (hsq : M ^ 2 < B ^ 2 * (1599 / 2400)) : x / residualStd3 a < B := by
  have hσ_pos := residualStd3_pos hA
  rw [div_lt_iff₀ hσ_pos]
  have hσ_sq : 1599 / 2400 ≤ residualStd3 a ^ 2 := by
    rw [residualStd3_sq hA]; exact sum_sq_drop3_ge_scaling hA
  have hBσ : 0 < B * residualStd3 a := mul_pos hB hσ_pos
  have hM_lt : M < B * residualStd3 a := by nlinarith [sq_nonneg (B * residualStd3 a - M)]
  linarith

/-- Normalized leading residual weight bound `a₃ / σ₃ < 216 / 1000` on `InHardFamilyA1`. -/
theorem leading_div_residualStd3_lt_A1 {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA1 : InHardFamilyA1 hn a) : a ⟨3, by omega⟩ / residualStd3 a < 216 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA1.1 (M := 7 / 40) (by norm_num) hA1.2 (by norm_num) (by norm_num)

/-- Normalized leading residual weight bound `a₃ / σ₃ < 41 / 100` on `InHardFamilyA`. -/
theorem leading_div_residualStd3_lt_A {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) : a ⟨3, by omega⟩ / residualStd3 a < 41 / 100 := by
  have h32 : a ⟨3, by omega⟩ ≤ a ⟨2, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  exact div_residualStd3_lt_of_sq_lt hA (M := 1 / 3) (by norm_num)
    (by linarith [hA.delta_nonneg]) (by norm_num) (by norm_num)

/-- First normalized threshold bound `(1 - a₀ - a₁ - a₂) / σ₃ < 32 / 1000`. -/
theorem threshold1_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩) / residualStd3 a < 32 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA (M := 1 / 40) (by norm_num)
    (by linarith [hA.one_sub_sum_le_three_delta, hA.delta_le]) (by norm_num) (by norm_num)

/-- Second normalized threshold bound `(1 - a₀ - a₁ + a₂) / σ₃ < 828 / 1000`. -/
theorem threshold2_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩) / residualStd3 a < 828 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA (M := 27 / 40) (by norm_num)
    (by linarith [hA.sub_thresholds_le_two_thirds_add_delta.1, hA.delta_le])
    (by norm_num) (by norm_num)

/-- Third normalized threshold bound `(1 - a₀ + a₁ - a₂) / σ₃ < 828 / 1000`. -/
theorem threshold3_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩) / residualStd3 a < 828 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA (M := 27 / 40) (by norm_num)
    (by linarith [hA.sub_thresholds_le_two_thirds_add_delta.2, hA.delta_le])
    (by norm_num) (by norm_num)

/-- Fourth normalized threshold bound `(1 + a₀ - a₁ - a₂) / σ₃ < 858 / 1000`. -/
theorem threshold4_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩) / residualStd3 a < 858 / 1000 := by
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  exact div_residualStd3_lt_of_sq_lt hA (M := 7 / 10) (by norm_num)
    (by linarith [hA.2.1, hA.2.2]) (by norm_num) (by norm_num)

/-- Fifth normalized threshold bound `(1 - a₀ + a₁ + a₂) / σ₃ < 1634 / 1000`. -/
theorem threshold5_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩) / residualStd3 a < 1634 / 1000 := by
  have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  exact div_residualStd3_lt_of_sq_lt hA (M := 4 / 3) (by norm_num)
    (by linarith [hA.delta_nonneg]) (by norm_num) (by norm_num)

/-- Sixth normalized threshold bound `(1 + a₀ - a₁ + a₂) / σ₃ < 1654 / 1000`. -/
theorem threshold6_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩) / residualStd3 a < 1654 / 1000 := by
  have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := hA.1.antitone (Fin.mk_le_mk.mpr (by omega))
  exact div_residualStd3_lt_of_sq_lt hA (M := 27 / 20) (by norm_num)
    (by linarith [hA.2.1, hA.2.2]) (by norm_num) (by norm_num)

/-- Seventh normalized threshold bound `(1 + a₀ + a₁ - a₂) / σ₃ < 1654 / 1000`. -/
theorem threshold7_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩) / residualStd3 a < 1654 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA (M := 27 / 20) (by norm_num)
    (by linarith [hA.2.1, hA.2.2]) (by norm_num) (by norm_num)

/-- Eighth normalized threshold bound `(1 + a₀ + a₁ + a₂) / σ₃ < 2452 / 1000`. -/
theorem threshold8_div_residualStd3_lt {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    (1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩) / residualStd3 a < 2452 / 1000 :=
  div_residualStd3_lt_of_sq_lt hA (M := 2) (by norm_num)
    (by linarith [hA.2.1]) (by norm_num) (by norm_num)

/-- The rescaled residual weights `i ↦ dropWeights 3 a i / residualStd3 a` are normalized. -/
theorem isNormalizedWeights_rescaledDrop3 {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) :
    IsNormalizedWeights fun i : Fin (n - 3) ↦ dropWeights 3 a i / residualStd3 a := by
  have hσ_pos := residualStd3_pos hA
  rw [isNormalizedWeights_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [dropWeights_apply]
    exact div_le_div_of_nonneg_right
      (hA.1.antitone (Fin.le_def.mpr (Nat.add_le_add_left hij 3))) hσ_pos.le
  · rw [dropWeights_apply]; exact div_pos (hA.1.pos _) hσ_pos
  · simp_rw [div_pow, ← Finset.sum_div, ← residualStd3_sq hA]
    exact div_self (pow_ne_zero 2 hσ_pos.ne')

/-- General two-sided residual tail lower bound from any one-sided Rademacher lower-bound
function `D`: if `t / σ₃ ≤ β` with `0 < β` and `a₃ / σ₃ ≤ α`, then
`2 * D α β ≤ Pr[|Y| ≥ t]`. -/
theorem two_mul_D_le_cubeProb_abs_ge_drop3 {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) (D : ℝ → ℝ → ℝ)
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω})
    {t α β : ℝ} (hβ : 0 < β) (hα : a ⟨3, by omega⟩ / residualStd3 a ≤ α)
    (ht : t / residualStd3 a ≤ β) :
    2 * D α β ≤
      cubeProb {ω : Fin (n - 3) → Bool | t ≤ |cubeRademacherSum (dropWeights 3 a) ω|} := by
  have hσ_pos := residualStd3_pos hA
  have ht' : t ≤ β * residualStd3 a := (div_le_iff₀ hσ_pos).mp ht
  have hmono : cubeProb {ω | β * residualStd3 a ≤ |cubeRademacherSum (dropWeights 3 a) ω|} ≤
      cubeProb {ω | t ≤ |cubeRademacherSum (dropWeights 3 a) ω|} :=
    cubeProb_mono fun _ hω ↦ ht'.trans hω
  have hsym := cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (mul_pos hβ hσ_pos)
  let w : Fin (n - 3) → ℝ := fun i ↦ dropWeights 3 a i / residualStd3 a
  have hscale : {ω : Fin (n - 3) → Bool | β ≤ cubeRademacherSum w ω} =
      {ω : Fin (n - 3) → Bool | β * residualStd3 a ≤ cubeRademacherSum (dropWeights 3 a) ω} := by
    ext ω
    have hsum_w :
        cubeRademacherSum w ω = cubeRademacherSum (dropWeights 3 a) ω / residualStd3 a := by
      simp only [w, cubeRademacherSum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Set.mem_ofPred_eq, hsum_w, le_div_iff₀ hσ_pos]
  have hw0 : w ⟨0, by omega⟩ ≤ α := by simpa [w, dropWeights_apply] using hα
  have hlow := hD (by omega : 1 ≤ n - 3) w (isNormalizedWeights_rescaledDrop3 hA) (β := β) hw0
  rw [hscale] at hlow; linarith

private theorem hardQ_lower_bounds_of_D {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) (D : ℝ → ℝ → ℝ)
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω})
    {α : ℝ} (hα : a ⟨3, by omega⟩ / residualStd3 a ≤ α) :
    2 * D α (32 / 1000) ≤ hardQ1 (by omega) a ∧
    2 * D α (828 / 1000) ≤ hardQ2 (by omega) a ∧
    2 * D α (828 / 1000) ≤ hardQ3 (by omega) a ∧
    2 * D α (858 / 1000) ≤ hardQ4 (by omega) a ∧
    2 * D α (1634 / 1000) ≤ hardQ5 (by omega) a ∧
    2 * D α (1654 / 1000) ≤ hardQ6 (by omega) a ∧
    2 * D α (1654 / 1000) ≤ hardQ7 (by omega) a ∧
    2 * D α (2452 / 1000) ≤ hardQ8 (by omega) a :=
  ⟨two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold1_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold2_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold3_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold4_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold5_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold6_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold7_div_residualStd3_lt hA)),
    two_mul_D_le_cubeProb_abs_ge_drop3 hA D hD (by norm_num) hα
      (le_of_lt (threshold8_div_residualStd3_lt hA))⟩

/-- All eight `q₁..q₈` lower bounds on `InHardFamilyA1` at leading parameter `216 / 1000`. -/
theorem hardQ_lower_bounds_of_D_A1 {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA1 : InHardFamilyA1 hn a) (D : ℝ → ℝ → ℝ)
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω}) :
    2 * D (216 / 1000) (32 / 1000) ≤ hardQ1 (by omega) a ∧
    2 * D (216 / 1000) (828 / 1000) ≤ hardQ2 (by omega) a ∧
    2 * D (216 / 1000) (828 / 1000) ≤ hardQ3 (by omega) a ∧
    2 * D (216 / 1000) (858 / 1000) ≤ hardQ4 (by omega) a ∧
    2 * D (216 / 1000) (1634 / 1000) ≤ hardQ5 (by omega) a ∧
    2 * D (216 / 1000) (1654 / 1000) ≤ hardQ6 (by omega) a ∧
    2 * D (216 / 1000) (1654 / 1000) ≤ hardQ7 (by omega) a ∧
    2 * D (216 / 1000) (2452 / 1000) ≤ hardQ8 (by omega) a :=
  hardQ_lower_bounds_of_D hA1.1 D hD (le_of_lt (leading_div_residualStd3_lt_A1 hA1))

/-- All eight `q₁..q₈` lower bounds on `InHardFamilyA` at leading parameter `41 / 100`. -/
theorem hardQ_lower_bounds_of_D_A {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) (D : ℝ → ℝ → ℝ)
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω}) :
    2 * D (41 / 100) (32 / 1000) ≤ hardQ1 (by omega) a ∧
    2 * D (41 / 100) (828 / 1000) ≤ hardQ2 (by omega) a ∧
    2 * D (41 / 100) (828 / 1000) ≤ hardQ3 (by omega) a ∧
    2 * D (41 / 100) (858 / 1000) ≤ hardQ4 (by omega) a ∧
    2 * D (41 / 100) (1634 / 1000) ≤ hardQ5 (by omega) a ∧
    2 * D (41 / 100) (1654 / 1000) ≤ hardQ6 (by omega) a ∧
    2 * D (41 / 100) (1654 / 1000) ≤ hardQ7 (by omega) a ∧
    2 * D (41 / 100) (2452 / 1000) ≤ hardQ8 (by omega) a :=
  hardQ_lower_bounds_of_D hA D hD (le_of_lt (leading_div_residualStd3_lt_A hA))

/-- Complete reduction of the hard subcase `InHardFamilyA` to three numerical `D`-sum
inequalities corresponding to `𝒜₁`, `𝒜₂`, and `𝒜₃`. -/
theorem cubeProb_ge_one_of_inHardFamilyA_of_D {n : ℕ} {hn : 4 ≤ n} {a : Fin n → ℝ}
    (hA : InHardFamilyA hn a) (D : ℝ → ℝ → ℝ)
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω})
    (hA1_sum : (3 / 4 : ℝ) ≤
      D (216 / 1000) (32 / 1000) + D (216 / 1000) (828 / 1000) +
      D (216 / 1000) (828 / 1000) + D (216 / 1000) (858 / 1000) +
      D (216 / 1000) (1634 / 1000) + D (216 / 1000) (1654 / 1000) +
      D (216 / 1000) (1654 / 1000) + D (216 / 1000) (2452 / 1000))
    (hA2_sum : (3 / 4 : ℝ) ≤
      793 / 2048 + D (41 / 100) (828 / 1000) +
      D (41 / 100) (828 / 1000) + D (41 / 100) (858 / 1000) +
      D (41 / 100) (1634 / 1000) + D (41 / 100) (1654 / 1000) +
      D (41 / 100) (1654 / 1000) + D (41 / 100) (2452 / 1000))
    (hA3_sum : (3 / 4 : ℝ) ≤
      D (41 / 100) (32 / 1000) + 37 / 256 + 37 / 256 +
      D (41 / 100) (858 / 1000) + D (41 / 100) (1634 / 1000) +
      D (41 / 100) (1654 / 1000) + D (41 / 100) (1654 / 1000) +
      D (41 / 100) (2452 / 1000)) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  refine cubeProb_ge_one_of_hardQ_sum_ge (by omega) a ?_
  rcases lemma_intothreeclasses hn hA with h1 | h2 | h3
  · rcases hardQ_lower_bounds_of_D_A1 h1 D hD with ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩; linarith
  · rcases hardQ_lower_bounds_of_D_A h2.1 D hD with ⟨_, q2, q3, q4, q5, q6, q7, q8⟩
    have q1 := h2.2; linarith
  · rcases hardQ_lower_bounds_of_D_A h3.1 D hD with ⟨q1, _, _, q4, q5, q6, q7, q8⟩
    have q2 := h3.2.1; have q3 := h3.2.2; linarith

end Papers.arxiv_2104_10005
