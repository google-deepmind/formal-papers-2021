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
public import Papers.arxiv_2104_10005.DPTableEval
public import Papers.arxiv_2104_10005.DPCert
public import Papers.arxiv_2104_10005.MeshBounds
public import Papers.arxiv_2104_10005.MainProofs
public import Papers.arxiv_2104_10005.HighDimensional
public import Papers.arxiv_2104_10005.NearExtremalF1Core
public import Papers.arxiv_2104_10005.ThreeClasses

import Mathlib.Tactic

/-!
# Unconditional Headline Theorems and Normalized Tail Bounds for `arXiv:2104.10005v4`

This module instantiates `dpAssumptions : DPAssumptions` via the certified dynamic-programming
soundness theorem `dpBound_le_cubeProb_gt`, the certified pointwise `stash_*` and three-class
bounds (`DPCert`), and the kernel-verified 2D and 3D adaptive mesh bounds (`MeshBounds`), and
exports all unconditional headline theorems and normalized Rademacher bounds of
`arXiv:2104.10005v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `editedarxivjune.tex`:
  - Introduction, Theorem 1.1 (`lines 103–108`): `thm_intro_olesz`, `olesz_normalized` (Eq. (15),
    `line 548`).
  - Introduction, Theorem 1.2 (`lines 113–118`): `thm_intro_olesz2`, `thm_intro_olesz2_fin`,
    `olesz2_normalized` (Section 5, `line 989`).
  - Introduction, Theorem 1.3 (`lines 121–126`): `thm_intro_lowther`,
    `thm_intro_lowther_zero_eq_zero`, `thm_intro_lowther_zero_counterexample`,
    `lowther_abs_normalized` (Section 3.5, `line 526`), `lowther_normalized`.
  - Introduction, Theorem 1.4 (`lines 134–139`): `thm_intro_dim`, `thm_intro_dim_fin`
    (re-exported from `HighDimensional`).
  - Section 6, Proposition 6.1 (`lines 1054–1056`): `prop_a1_ge_14_15` (re-exported from
    `NearExtremalF1Core`).
  - Section 6, Proposition 6.2 (`lines 1066–1068`): `prop_combinedprops`.
  - Section 6.1, Proposition 6.3 (`lines 1104–1106`): `prop_firstpart`.
  - Section 7, Proposition 7.1 (`lines 1384–1389`): `prop_0_035`
    (re-exported from `HighDimensional`).
  - Appendix B, Proposition B.1 (`lines 1570–1572`): `prop_secondpart`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory

/-! ### Instantiation of `DPAssumptions` -/

/-- Certified dynamic-programming and mesh bound package instantiating `DPAssumptions` with
`D := dpBound` under standard Lean axioms. -/
noncomputable def dpAssumptions : DPAssumptions where
  D := dpBound
  D_le_cubeProb_gt := fun hm w hw _ _ hα ↦ dpBound_le_cubeProb_gt hm w hw hα
  stash_035_035 := stash_035_035
  stash_03_1 := stash_03_1
  stash_03_sqrt051 := stash_03_sqrt051
  stash_04_1 := stash_04_1
  stash_05_05 := stash_05_05
  stash_034_142 := stash_034_142
  stash_043_142 := stash_043_142
  stash_051_101 := stash_051_101
  threeClasses_A1 := threeClasses_A1
  threeClasses_A2 := threeClasses_A2
  threeClasses_A3 := threeClasses_A3
  mesh_0325 := fun h3 h7 ha₂0 ha₂₁ h12 ↦
    mesh_0325_cert tableRowAntitone tableColAntitone h3 h7 ha₂0 ha₂₁ h12
  mesh_025 := fun ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl ↦
    mesh_025_cert tableRowAntitone tableColAntitone
      ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl
  mesh_16 := fun h4 h6 ha₂0 ha₂₁ h12 ↦
    mesh_16_cert tableRowAntitone tableColAntitone h4 h6 ha₂0 ha₂₁ h12

/-- Definitional projection equality `dpAssumptions.D = dpBound`. -/
theorem dpAssumptions_D : dpAssumptions.D = dpBound := by
  unfold dpAssumptions; rfl

/-! ### Unconditional Headline Theorems and Normalized Tail Bounds -/

/-- Theorem 1.1: any finite Rademacher sum `X = ∑ i, a i * ε i`
satisfies `Pr[X ≥ √Var(X)] ≥ 6 / 64` (`= 3 / 32`). -/
theorem thm_intro_olesz {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    (6 / 64 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) ≤ ∑ i, a i * ε i ω} :=
  thm_intro_olesz_of_DP dpAssumptions hε a

/-- Normalized form (Eq. (15), Section 4): every normalized Rademacher sum
satisfies `Pr[X ≥ 1] ≥ 3 / 32`. -/
theorem olesz_normalized {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  olesz_normalized_of_DP dpAssumptions ha

/-- Theorem 1.2: any finite Rademacher sum `X = ∑ i, a i * ε i`
with at least two nonzero coordinates satisfies `Pr[X > √Var(X)] ≥ 1 / 16`. -/
theorem thm_intro_olesz2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ)
    (h2 : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0) :
    (1 / 16 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) < ∑ i, a i * ε i ω} :=
  thm_intro_olesz2_of_DP dpAssumptions hε a h2

/-- Indexed `Fin n` specialization of Theorem 1.2: for `n ≥ 2` and
`a₀, a₁ > 0`, `Pr[X > √Var(X)] ≥ 1 / 16`. -/
theorem thm_intro_olesz2_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {P : Measure Ω} {ε : Fin n → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : Fin n → ℝ) (ha₀ : 0 < a ⟨0, by omega⟩) (ha₁ : 0 < a ⟨1, by omega⟩) :
    (1 / 16 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) < ∑ i, a i * ε i ω} :=
  thm_intro_olesz2_fin_of_DP dpAssumptions hn hε a ha₀ ha₁

/-- Normalized form (Section 5): every normalized Rademacher sum with at least
two positive weights satisfies `Pr[X > 1] ≥ 1 / 16`. -/
theorem olesz2_normalized {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    (1 / 16 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 < cubeRademacherSum a ω} :=
  olesz2_normalized_of_DP dpAssumptions hn ha

/-- Theorem 1.3: any nonzero finite Rademacher sum
`X = ∑ i, a i * ε i` satisfies `Pr[X > 0.35 √Var(X)] ≥ 1 / 4`. -/
theorem thm_intro_lowther {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) :
    (1 / 4 : ℝ) ≤
      P.real {ω | (35 / 100 : ℝ) * Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) <
        ∑ i, a i * ε i ω} :=
  thm_intro_lowther_of_DP dpAssumptions hε a ha

/-- Degenerate zero-weight behavior for Theorem 1.3 (`editedarxivjune.tex:121-126`): whenever
`∀ i, a i = 0`, the Rademacher sum vanishes identically and `Pr[X > 0.35 √Var(X)] = 0 < 1 / 4`,
showing that the nonzero-weight hypothesis `(ha : ∃ i, a i ≠ 0)` in `thm_intro_lowther` is
necessary and sharp. -/
theorem thm_intro_lowther_zero_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : ι → ℝ) (ha : ∀ i, a i = 0) :
    P.real {ω | (35 / 100 : ℝ) * Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) <
      ∑ i, a i * ε i ω} = 0 := by
  have hsum : ∀ ω, (∑ i, a i * ε i ω) = 0 := fun ω ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [ha i, zero_mul]
  have hsq : ∑ i, a i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [ha i]; norm_num
  rw [hε.variance_sum_eq a, hsq, Real.sqrt_zero, mul_zero]
  simp only [hsum, lt_self_iff_false, Set.ofPred_false, measureReal_empty]

/-- Concrete genuine-carrier counterexample to the unrestricted literal statement of Theorem 1.3
(`editedarxivjune.tex:121-126`): on the canonical Boolean cube `(Fin 2 → Bool)` with
`uniformBoolCubeMeasure (Fin 2)` and zero weights `a = 0`, `IsRademacherFamily P ε` holds while
`Pr[X > 0.35 √Var(X)] = 0 < 1 / 4`. -/
theorem thm_intro_lowther_zero_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Fin 2 → Ω → ℝ)
      (a : Fin 2 → ℝ), IsRademacherFamily P ε ∧
      P.real {ω | (35 / 100 : ℝ) * Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) <
        ∑ i, a i * ε i ω} = 0 ∧
      ¬ ((1 / 4 : ℝ) ≤
        P.real {ω | (35 / 100 : ℝ) * Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) <
          ∑ i, a i * ε i ω}) := by
  refine ⟨Fin 2 → Bool, inferInstance, uniformBoolCubeMeasure (Fin 2),
    fun i ω ↦ CommunicationComplexity.boolSign (ω i), (fun _ : Fin 2 ↦ (0 : ℝ)),
    isRademacherFamily_uniformBoolCubeMeasure (Fin 2), ?_, ?_⟩
  · exact thm_intro_lowther_zero_eq_zero
      (isRademacherFamily_uniformBoolCubeMeasure (Fin 2))
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ rfl)
  · rw [thm_intro_lowther_zero_eq_zero
      (isRademacherFamily_uniformBoolCubeMeasure (Fin 2))
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ rfl)]
    norm_num

/-- Two-sided normalized `1 / √7`-type bound (Section 3.5):
`Pr[|X| > 0.35] ≥ 1 / 2` for every normalized Rademacher sum. -/
theorem lowther_abs_normalized {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    (1 / 2 : ℝ) ≤ cubeProb {ω : Fin n → Bool | (35 / 100 : ℝ) < |cubeRademacherSum a ω|} :=
  lowther_abs_normalized_of_DP dpAssumptions ha

/-- One-sided normalized `1 / √7`-type bound (Section 3.5): `Pr[X > 0.35] ≥ 1 / 4` for every
normalized Rademacher sum. -/
theorem lowther_normalized {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    (1 / 4 : ℝ) ≤ cubeProb {ω : Fin n → Bool | (35 / 100 : ℝ) < cubeRademacherSum a ω} :=
  lowther_normalized_of_DP dpAssumptions ha

/-- Proposition 6.3 (Section 6.1): every weight collection in `F₁(10⁻⁹)`
satisfies `Pr[X ≥ 1] ≥ 7 / 64`. -/
theorem prop_firstpart {n : ℕ} {a : Fin n → ℝ} (hF1 : InFamilyF1 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  prop_firstpart_of_DP dpAssumptions hF1

/-- Proposition B.1 (Appendix B): every weight collection in `F₂(10⁻⁹)`
satisfies `Pr[X ≥ 1] ≥ 7 / 64`. -/
theorem prop_secondpart {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  prop_secondpart_of_DP dpAssumptions hF2

/-- Proposition 6.2 (Section 6): every weight collection in
`F₁(10⁻⁹) ∪ F₂(10⁻⁹)` satisfies `Pr[X ≥ 1] ≥ 7 / 64`. -/
theorem prop_combinedprops {n : ℕ} {a : Fin n → ℝ}
    (hF : InFamilyF1 (1 / 10 ^ 9) a ∨ InFamilyF2 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  prop_combinedprops_of_DP dpAssumptions hF

/-! ### Unconditional Non-Degenerate Witness Theorems -/

private theorem antitone_of_fin_succ_le {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hstep : ∀ i : Fin n, a i.succ ≤ a i.castSucc) :
    Antitone a := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i ≤ j at hij
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hstep ⟨k, by omega⟩).trans (ih (by omega) (by omega))

/-- Unconditional non-degenerate witness inhabiting `IsNormalizedWeights` (on `Fin 4` with
uniform extremal Oleszkiewicz weights `1 / 2`). -/
theorem exists_isNormalizedWeights : ∃ (n : ℕ) (a : Fin n → ℝ), IsNormalizedWeights a := by
  refine ⟨4, fun _ ↦ 1 / 2, (isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro _ _ _; exact le_rfl
  · intro _; norm_num
  · norm_num

/-- Unconditional non-degenerate witness inhabiting `InFamilyF1 (1 / 10 ^ 9)` (on `Fin 7`
rational weights satisfying `a₀ + a₁ < 1` and `a₁ ≥ 1 / 2 - 10⁻⁹`). -/
theorem exists_inFamilyF1 :
    ∃ (n : ℕ) (a : Fin n → ℝ), InFamilyF1 (1 / 10 ^ 9) a := by
  let a : Fin 7 → ℝ := ![
    1 / 2,
    9999900000 / 19999800001,
    2 / 5,
    2 / 5,
    3 / 10,
    3 / 10,
    199999 / 39999600002
  ]
  refine ⟨7, a, (inFamilyF1_iff _ _).mpr ⟨by omega, (isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩,
    ?_, ?_⟩⟩
  · refine antitone_of_fin_succ_le fun i ↦ ?_
    fin_cases i <;> norm_num [a]
  · intro i
    fin_cases i <;> norm_num [a]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [a]
  · norm_num [a]
  · norm_num [a]

/-- Unconditional non-degenerate witness inhabiting `InFamilyF2 (1 / 10 ^ 9)` (on `Fin 10`
rational weights near `(2 / 3, 1 / 3, ...)` with `a₀ + a₁ < 1`). -/
theorem exists_inFamilyF2 :
    ∃ (n : ℕ) (a : Fin n → ℝ), InFamilyF2 (1 / 10 ^ 9) a := by
  let a : Fin 10 → ℝ := ![
    2 / 3,
    6666600000 / 19999800001,
    4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15,
    2 / 15,
    199999 / 59999400003
  ]
  refine ⟨10, a, (inFamilyF2_iff _ _).mpr ⟨by omega, (isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩⟩
  · refine antitone_of_fin_succ_le fun i ↦ ?_
    fin_cases i <;> norm_num [a]
  · intro i
    fin_cases i <;> norm_num [a]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [a]
  · norm_num [a]
  · norm_num [a]
  · norm_num [a]

/-- Unconditional non-degenerate witness inhabiting `InFamilyF3 (1 / 10 ^ 9)` (on `Fin 16`
rational weights near `(1 / 3, 1 / 3, 1 / 3, ...)` with `a₀ + a₁ + a₂ < 1`). -/
theorem exists_inFamilyF3 :
    ∃ (n : ℕ) (a : Fin n → ℝ), InFamilyF3 (1 / 10 ^ 9) a := by
  let a : Fin 16 → ℝ := ![
    1 / 3,
    1 / 3,
    6666600000 / 19999800001,
    4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15, 4 / 15,
    2 / 15,
    1 / 15,
    1 / 15,
    199999 / 59999400003
  ]
  refine ⟨16, a, (inFamilyF3_iff _ _).mpr ⟨by omega, (isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩,
    ?_, ?_⟩⟩
  · refine antitone_of_fin_succ_le fun i ↦ ?_
    fin_cases i <;> norm_num [a]
  · intro i
    fin_cases i <;> norm_num [a]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [a]
  · norm_num [a]
  · norm_num [a]

/-- Unconditional non-degenerate witness inhabiting `InHardFamilyA` (on `Fin 9` with uniform
weights `1 / 3`). -/
theorem exists_inHardFamilyA :
    ∃ (n : ℕ) (hn : 4 ≤ n) (a : Fin n → ℝ), InHardFamilyA hn a := by
  refine ⟨9, by omega, fun _ ↦ 1 / 3, (inHardFamilyA_iff _ _).mpr
    ⟨(isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro _ _ _; exact le_rfl
  · intro _; norm_num
  · norm_num
  · norm_num
  · norm_num

end Papers.arxiv_2104_10005
