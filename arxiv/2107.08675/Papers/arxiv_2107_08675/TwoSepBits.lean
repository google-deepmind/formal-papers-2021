module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.RankinBound
public import Papers.arxiv_2107_08675.SepBitSetup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Qubit $SEP$ Distinguishability, Dimension Mismatch, and Capacity $12$

This module formalizes the complete pairwise distinguishability analysis of $\Omega[12]$, the
4-qubit quantum vs. two-$SEP$-bit separation for $\mathcal{P}_D^{[12]}$, the exact
operational vs. information dimension mismatch ($4 < 12$), and the sharp no-go capacity bound
($\mathcal{I}(\mathbb{C}^2 \otimes_{\min} \mathbb{C}^2) = 12$) under standard Lean axioms:

1. **Local unitaries and pairwise distinguishability of $\Omega[12]$**:
   - Inclusion of quantum effects in $SEP$ effects (`sepTheory_isEffect_of_quantumTheory`),
   - Explicit single-qubit local unitaries `table1SingleUnitary` built from
     $\mathcal{U} = \{A_0^y, A_0^z, B_0^x, B_0^y, A_1^y, A_1^z, B_1^x, B_1^y\}$ and conjugated
     binary $SEP$ measurements `table1Measurement` distinguishing all cross-axis state pairs,
   - Local quantum projector distinguishability for all distinct same-axis pairs
     (`omega12State_quantumDistinguishable_same_axis`) and quantum indistinguishability of
     non-orthogonal pairs such as $\{\omega_{xx}, \omega_{zz}\}$
     (`not_quantum_distinguishable_omega_xx_zz`),
   - Full pairwise distinguishability `omega12State_isPairwiseDistinguishable` and
     `omega12Fin_isPairwiseDistinguishable`.
2. **Two $SEP$-bits vs. three and four qubits in $\mathcal{P}_D^{[12]}$**:
   - Two $SEP$-bits win $\mathcal{P}_D^{[12]}$ (`theo1_two_sepBits_win_twelve`), three qubits in
     quantum composition cannot (`theo1_three_qubits_cannot_win_twelve`), four qubits suffice
     (`theo1_four_qubits_win_twelve`), and the unified threshold (`theo1_twelve_message_game`).
3. **Exact information dimension $12$ and dimension mismatch**:
   - Pure-product Bloch overlap bounds (`sepEffect_pureBloch_overlap_bounds`) and 6D Euclidean
     embedding `blochPair6`,
   - General conic reduction from arbitrary normalized mixed states in `sepTheory (Fin 2) (Fin 2)`
     to pure product Bloch states (`twoSepBits_card_pairwiseDistinguishable_le_twelve`),
   - Exact information dimension $\mathcal{I}(\mathbb{C}^2 \otimes_{\min} \mathbb{C}^2) = 12$
     (`twoSepBits_hasInformationDim_twelve`, `twoSepBits_informationDim_eq_twelve`), sharp game
     threshold `lemma1_two_sepBits_canWin_iff` / `lemma1_two_sepBits_cannot_win_gt_twelve`, and
     dimension mismatch `coro1_two_sepBits_dimension_mismatch` ($4 < 12$).

## Main declarations

- `sepTheory_isEffect_of_quantumTheory`, `table1SingleUnitary`,
  `hermUnitaryConj_table1SingleUnitary_xy`, `hermUnitaryConj_table1SingleUnitary_xz`,
  `hermUnitaryConj_table1SingleUnitary_yz`, `table1Measurement`,
  `table1Measurement_isMeasurement`, `omega12State_distinguishable_cross_axis`,
  `omega12State_quantumDistinguishable_same_axis`, `not_quantum_distinguishable_omega_xx_zz`,
  `omega12State_isPairwiseDistinguishable`, `omega12Fin_isPairwiseDistinguishable`.
- `theo1_two_sepBits_win_twelve`, `theo1_three_qubits_cannot_win_twelve`,
  `theo1_four_qubits_win_twelve`, `theo1_twelve_message_game`.
- `twoSepBits_hasOperationalDim_four`, `twoSepBits_operationalDim_eq_four`, `blochPair6`,
  `inner_blochPair6`, `blochPair6_ne_zero`, `sepEffect_pureBloch_overlap_bounds`,
  `twoSepBits_card_pairwiseDistinguishable_le_twelve`, `twoSepBits_hasInformationDim_twelve`,
  `twoSepBits_informationDim_eq_twelve`, `coro1_two_sepBits_dimension_mismatch`,
  `lemma1_two_sepBits_canWin_iff`, `lemma1_two_sepBits_cannot_win_gt_twelve`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Theorem 1 (``, lines 223–228) and Supplemental Detailed Proof (lines 473–597):
    `theo1_two_sepBits_win_twelve`, `theo1_three_qubits_cannot_win_twelve`,
    `theo1_four_qubits_win_twelve`, `theo1_twelve_message_game`.
  - Table I (``, Supplemental lines 553–596): `table1SingleUnitary`,
    `table1Measurement`, `omega12State_distinguishable_cross_axis`,
    `omega12State_quantumDistinguishable_same_axis`, `omega12State_isPairwiseDistinguishable`.
  - Corollary 1 (``, lines 230–235): `twoSepBits_hasOperationalDim_four`,
    `coro1_two_sepBits_dimension_mismatch`.
  - Lemma 1 (``, lines 237–239) and Supplemental Proof (lines 598–615):
    `sepEffect_pureBloch_overlap_bounds`, `blochPair6`,
    `twoSepBits_card_pairwiseDistinguishable_le_twelve`, `twoSepBits_hasInformationDim_twelve`,
    `lemma1_two_sepBits_canWin_iff`, `lemma1_two_sepBits_cannot_win_gt_twelve`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Local unitaries and pairwise distinguishability of $\Omega[12]$ -/

/-- Every effect of `quantumTheory (m × n)` is also a valid effect of `sepTheory m n`, since
$(V_{AB}^{\mathcal{Q}})_+^\star \subseteq (V_{AB}^{SEP})_+^\star$. -/
theorem sepTheory_isEffect_of_quantumTheory {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix.HermFrobenius (m × n)}
    (hE : (quantumTheory (m × n)).IsEffect E) :
    (sepTheory m n).IsEffect E := by
  rw [quantumTheory_isEffect_iff] at hE
  rw [sepTheory_isEffect_iff]
  refine ⟨hermPsdCone_le_maxSepProperCone m n (ProperCone.mem_hermPsdCone_iff.mpr hE.1), ?_⟩
  refine hermPsdCone_le_maxSepProperCone m n (ProperCone.mem_hermPsdCone_iff.mpr ?_)
  simpa [map_sub, toMatrix_hermUnit] using hE.2

/-- Single-qubit local unitary mapping ordered cross-axis Pauli eigenstates
`pauliSingleState κ₁ s₁` and `pauliSingleState κ₂ s₂` (`(κ₁, κ₂)` among `(x, y)`, `(x, z)`,
`(y, z)`) to $\ket{x}\bra{x}$ and $\ket{z}\bra{z}$. -/
def table1SingleUnitary (κ₁ κ₂ : PauliAxis) (s₁ s₂ : Bool) : Matrix.unitaryGroup (Fin 2) ℂ :=
  match κ₁, κ₂ with
  | .x, .y => (if s₁ then unitaryB0x else unitaryB1x) * (if s₂ then unitaryA0y else unitaryA1y)
  | .x, .z =>
      if s₂ then (if s₁ then unitaryB0x else unitaryB1x) * unitaryA0z
      else (if s₁ then unitaryB1x else unitaryB0x) * unitaryA1z
  | .y, .z => (if s₁ then unitaryB0y else unitaryB1y) * (if s₂ then unitaryA0z else unitaryA1z)
  | _, _ => 1

/-- Definitional formula for `table1SingleUnitary`. -/
theorem table1SingleUnitary_def (κ₁ κ₂ : PauliAxis) (s₁ s₂ : Bool) :
    table1SingleUnitary κ₁ κ₂ s₁ s₂ =
      match κ₁, κ₂ with
      | .x, .y =>
          (if s₁ then unitaryB0x else unitaryB1x) * (if s₂ then unitaryA0y else unitaryA1y)
      | .x, .z =>
          if s₂ then (if s₁ then unitaryB0x else unitaryB1x) * unitaryA0z
          else (if s₁ then unitaryB1x else unitaryB0x) * unitaryA1z
      | .y, .z =>
          (if s₁ then unitaryB0y else unitaryB1y) * (if s₂ then unitaryA0z else unitaryA1z)
      | _, _ => 1 := by
  rfl

/-- Conjugation action of `table1SingleUnitary .x .y s₁ s₂` sending `(x, s₁)` to `(x, true)` and
`(y, s₂)` to `(z, true)`. -/
theorem hermUnitaryConj_table1SingleUnitary_xy (s₁ s₂ : Bool) :
    hermUnitaryConj (table1SingleUnitary .x .y s₁ s₂) (pauliSingleState .x s₁) =
        pauliSingleState .x true ∧
      hermUnitaryConj (table1SingleUnitary .x .y s₁ s₂) (pauliSingleState .y s₂) =
        pauliSingleState .z true := by
  cases s₁ <;> cases s₂ <;> simp [table1SingleUnitary]

/-- Conjugation action of `table1SingleUnitary .x .z s₁ s₂` sending `(x, s₁)` to `(x, true)` and
`(z, s₂)` to `(z, true)`. -/
theorem hermUnitaryConj_table1SingleUnitary_xz (s₁ s₂ : Bool) :
    hermUnitaryConj (table1SingleUnitary .x .z s₁ s₂) (pauliSingleState .x s₁) =
        pauliSingleState .x true ∧
      hermUnitaryConj (table1SingleUnitary .x .z s₁ s₂) (pauliSingleState .z s₂) =
        pauliSingleState .z true := by
  cases s₁ <;> cases s₂ <;> simp [table1SingleUnitary]

/-- Conjugation action of `table1SingleUnitary .y .z s₁ s₂` sending `(y, s₁)` to `(x, true)` and
`(z, s₂)` to `(z, true)`. -/
theorem hermUnitaryConj_table1SingleUnitary_yz (s₁ s₂ : Bool) :
    hermUnitaryConj (table1SingleUnitary .y .z s₁ s₂) (pauliSingleState .y s₁) =
        pauliSingleState .x true ∧
      hermUnitaryConj (table1SingleUnitary .y .z s₁ s₂) (pauliSingleState .z s₂) =
        pauliSingleState .z true := by
  cases s₁ <;> cases s₂ <;> simp [table1SingleUnitary]

/-- Conjugated binary $SEP$ measurement
$\mathcal{M}' = \{(U_1^\dagger \otimes U_2^\dagger) E_1 (U_1 \otimes U_2),
(U_1^\dagger \otimes U_2^\dagger) E_2 (U_1 \otimes U_2)\}$ formed from `sepBaseMeasurement`. -/
def table1Measurement (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    Fin 2 → Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  fun k => hermUnitaryConj (kroneckerUnitary (star U₁) (star U₂)) (sepBaseMeasurement k)

/-- Function-level unfolding of `table1Measurement`. -/
theorem table1Measurement_def (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    table1Measurement U₁ U₂ =
      fun k => hermUnitaryConj (kroneckerUnitary (star U₁) (star U₂)) (sepBaseMeasurement k) := by
  rfl

/-- Outcome evaluation of `table1Measurement`. -/
@[simp]
theorem table1Measurement_apply (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 2) :
    table1Measurement U₁ U₂ k =
      hermUnitaryConj (kroneckerUnitary (star U₁) (star U₂)) (sepBaseMeasurement k) := by
  rfl

/-- Every `table1Measurement U₁ U₂` is a valid binary measurement in
`sepTheory (Fin 2) (Fin 2)`. -/
theorem table1Measurement_isMeasurement (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
    (sepTheory (Fin 2) (Fin 2)).IsMeasurement (table1Measurement U₁ U₂) :=
  localUnitaryConj_sepMeasurement_isMeasurement U₁ U₂ sepBaseMeasurement_isMeasurement

private lemma kroneckerUnitary_star {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U₁ : Matrix.unitaryGroup m ℂ) (U₂ : Matrix.unitaryGroup n ℂ) :
    kroneckerUnitary (star U₁) (star U₂) = star (kroneckerUnitary U₁ U₂) := by
  apply Subtype.ext
  rw [coe_kroneckerUnitary]
  change (U₁ : Matrix m m ℂ)ᴴ ⊗ₖ (U₂ : Matrix n n ℂ)ᴴ =
    (kroneckerUnitary U₁ U₂ : Matrix (m × n) (m × n) ℂ)ᴴ
  rw [coe_kroneckerUnitary, Matrix.conjTranspose_kronecker]

private lemma inner_hermUnitaryConj_star_left {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix.unitaryGroup m ℂ) (E X : Matrix.HermFrobenius m) :
    ⟪hermUnitaryConj (star W) E, X⟫_ℝ = ⟪E, hermUnitaryConj W X⟫_ℝ := by
  rw [← inner_hermUnitaryConj W (hermUnitaryConj (star W) E) X, ← hermUnitaryConj_mul_eq]
  have hmul : W * star W = 1 := by
    apply Subtype.ext
    exact Matrix.mem_unitaryGroup_iff.mp W.2
  rw [hmul, hermUnitaryConj_one_eq]

private lemma hermUnitaryConj_omega12State_ordered {κ₁ κ₂ : PauliAxis}
    (hord : (κ₁ = .x ∧ κ₂ = .y) ∨ (κ₁ = .x ∧ κ₂ = .z) ∨ (κ₁ = .y ∧ κ₂ = .z))
    (a₁ b₁ a₂ b₂ : Bool) :
    let U₁ := table1SingleUnitary κ₁ κ₂ a₁ a₂
    let U₂ := table1SingleUnitary κ₁ κ₂ b₁ b₂
    hermUnitaryConj (kroneckerUnitary U₁ U₂) (omega12State (κ₁, a₁, b₁)) =
        omega12State (.x, true, true) ∧
      hermUnitaryConj (kroneckerUnitary U₁ U₂) (omega12State (κ₂, a₂, b₂)) =
        omega12State (.z, true, true) := by
  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hA1, hA2⟩ := hermUnitaryConj_table1SingleUnitary_xy a₁ a₂
    obtain ⟨hB1, hB2⟩ := hermUnitaryConj_table1SingleUnitary_xy b₁ b₂
    simp only [omega12State_def, hermUnitaryConj_kronecker_eq, hA1, hB1, hA2, hB2, and_self]
  · obtain ⟨hA1, hA2⟩ := hermUnitaryConj_table1SingleUnitary_xz a₁ a₂
    obtain ⟨hB1, hB2⟩ := hermUnitaryConj_table1SingleUnitary_xz b₁ b₂
    simp only [omega12State_def, hermUnitaryConj_kronecker_eq, hA1, hB1, hA2, hB2, and_self]
  · obtain ⟨hA1, hA2⟩ := hermUnitaryConj_table1SingleUnitary_yz a₁ a₂
    obtain ⟨hB1, hB2⟩ := hermUnitaryConj_table1SingleUnitary_yz b₁ b₂
    simp only [omega12State_def, hermUnitaryConj_kronecker_eq, hA1, hB1, hA2, hB2, and_self]

/-- Cross-axis distinguishability in $\Omega[12]$: for any `idx₁, idx₂ : Omega12Idx` on distinct
Pauli axes (`idx₁.1 ≠ idx₂.1`), there exist local unitaries `U₁, U₂` (built from
`table1SingleUnitary`) and an outcome `k : Fin 2` of `table1Measurement U₁ U₂` distinguishing
`omega12State idx₁` and `omega12State idx₂` with certainty. -/
theorem omega12State_distinguishable_cross_axis {idx₁ idx₂ : Omega12Idx}
    (hκ : idx₁.1 ≠ idx₂.1) :
    ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 2),
      (sepTheory (Fin 2) (Fin 2)).IsMeasurement (table1Measurement U₁ U₂) ∧
        ⟪table1Measurement U₁ U₂ k, omega12State idx₁⟫_ℝ = 1 ∧
        ⟪table1Measurement U₁ U₂ k, omega12State idx₂⟫_ℝ = 0 := by
  rcases idx₁ with ⟨κ₁, a₁, b₁⟩
  rcases idx₂ with ⟨κ₂, a₂, b₂⟩
  dsimp only at hκ
  have forward_case :
      (κ₁ = .x ∧ κ₂ = .y) ∨ (κ₁ = .x ∧ κ₂ = .z) ∨ (κ₁ = .y ∧ κ₂ = .z) →
        ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 2),
          (sepTheory (Fin 2) (Fin 2)).IsMeasurement (table1Measurement U₁ U₂) ∧
            ⟪table1Measurement U₁ U₂ k, omega12State (κ₁, a₁, b₁)⟫_ℝ = 1 ∧
            ⟪table1Measurement U₁ U₂ k, omega12State (κ₂, a₂, b₂)⟫_ℝ = 0 := by
    intro hord
    let U₁ := table1SingleUnitary κ₁ κ₂ a₁ a₂
    let U₂ := table1SingleUnitary κ₁ κ₂ b₁ b₂
    obtain ⟨hc1, hc2⟩ := hermUnitaryConj_omega12State_ordered hord a₁ b₁ a₂ b₂
    refine ⟨U₁, U₂, 0, table1Measurement_isMeasurement U₁ U₂, ?_, ?_⟩
    · rw [table1Measurement_apply, sepBaseMeasurement_zero, kroneckerUnitary_star,
        inner_hermUnitaryConj_star_left, hc1]
      exact sepBaseE1_E2_omega_xx_zz.1
    · rw [table1Measurement_apply, sepBaseMeasurement_zero, kroneckerUnitary_star,
        inner_hermUnitaryConj_star_left, hc2]
      exact sepBaseE1_E2_omega_xx_zz.2.1
  have reverse_case :
      (κ₂ = .x ∧ κ₁ = .y) ∨ (κ₂ = .x ∧ κ₁ = .z) ∨ (κ₂ = .y ∧ κ₁ = .z) →
        ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 2),
          (sepTheory (Fin 2) (Fin 2)).IsMeasurement (table1Measurement U₁ U₂) ∧
            ⟪table1Measurement U₁ U₂ k, omega12State (κ₁, a₁, b₁)⟫_ℝ = 1 ∧
            ⟪table1Measurement U₁ U₂ k, omega12State (κ₂, a₂, b₂)⟫_ℝ = 0 := by
    intro hord
    let U₁ := table1SingleUnitary κ₂ κ₁ a₂ a₁
    let U₂ := table1SingleUnitary κ₂ κ₁ b₂ b₁
    obtain ⟨hc2, hc1⟩ := hermUnitaryConj_omega12State_ordered hord a₂ b₂ a₁ b₁
    refine ⟨U₁, U₂, 1, table1Measurement_isMeasurement U₁ U₂, ?_, ?_⟩
    · rw [table1Measurement_apply, sepBaseMeasurement_one, kroneckerUnitary_star,
        inner_hermUnitaryConj_star_left, hc1]
      exact sepBaseE1_E2_omega_xx_zz.2.2.2
    · rw [table1Measurement_apply, sepBaseMeasurement_one, kroneckerUnitary_star,
        inner_hermUnitaryConj_star_left, hc2]
      exact sepBaseE1_E2_omega_xx_zz.2.2.1
  cases κ₁ <;> cases κ₂
  · exact absurd rfl hκ
  · exact forward_case (Or.inl ⟨rfl, rfl⟩)
  · exact forward_case (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact reverse_case (Or.inl ⟨rfl, rfl⟩)
  · exact absurd rfl hκ
  · exact forward_case (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact reverse_case (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact reverse_case (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact absurd rfl hκ

private lemma hermUnit_sub_pauliSingleState (κ : PauliAxis) (s : Bool) :
    hermUnit (Fin 2) - pauliSingleState κ s = pauliSingleState κ (!s) := by
  rw [sub_eq_iff_eq_add]
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [toMatrix_hermUnit, pauliSingleState_def, blochState_def, blochMatrix_apply] <;>
    ring

private lemma inner_pauliSingleState (κ : PauliAxis) (s₁ s₂ : Bool) :
    ⟪pauliSingleState κ s₁, pauliSingleState κ s₂⟫_ℝ = if s₁ = s₂ then 1 else 0 := by
  rw [pauliSingleState_def, pauliSingleState_def, Matrix.HermFrobenius.inner_eq_re_trace_mul,
    toMatrix_hermBlochState, toMatrix_hermBlochState, re_trace_blochState_mul]
  cases κ <;> cases s₁ <;> cases s₂ <;> simp [dotProduct, Fin.sum_univ_three]

private lemma hermKronecker_pauli_unit_isQuantumEffect (κ : PauliAxis) (s : Bool) :
    (quantumTheory (Fin 2 × Fin 2)).IsEffect
      (hermKronecker (pauliSingleState κ s) (hermUnit (Fin 2))) := by
  rw [StateEffectSpace.isEffect_iff, quantumTheory_unit,
    quantumTheory_effectCone_eq_stateCone, quantumTheory_stateCone]
  refine ⟨hermKronecker_mem_hermPsdCone (pauliSingleState_mem_hermPsdCone κ s)
    (hermUnit_mem_hermPsdCone (Fin 2)), ?_⟩
  have hsub : hermUnit (Fin 2 × Fin 2) -
      hermKronecker (pauliSingleState κ s) (hermUnit (Fin 2)) =
      hermKronecker (pauliSingleState κ (!s)) (hermUnit (Fin 2)) := by
    rw [sub_eq_iff_eq_add, ← hermKronecker_add_left, ← sub_eq_iff_eq_add.mp
      (hermUnit_sub_pauliSingleState κ s), hermKronecker_unit]
  rw [hsub]
  exact hermKronecker_mem_hermPsdCone (pauliSingleState_mem_hermPsdCone κ (!s))
    (hermUnit_mem_hermPsdCone (Fin 2))

private lemma hermKronecker_unit_pauli_isQuantumEffect (κ : PauliAxis) (s : Bool) :
    (quantumTheory (Fin 2 × Fin 2)).IsEffect
      (hermKronecker (hermUnit (Fin 2)) (pauliSingleState κ s)) := by
  rw [StateEffectSpace.isEffect_iff, quantumTheory_unit,
    quantumTheory_effectCone_eq_stateCone, quantumTheory_stateCone]
  refine ⟨hermKronecker_mem_hermPsdCone (hermUnit_mem_hermPsdCone (Fin 2))
    (pauliSingleState_mem_hermPsdCone κ s), ?_⟩
  have hsub : hermUnit (Fin 2 × Fin 2) -
      hermKronecker (hermUnit (Fin 2)) (pauliSingleState κ s) =
      hermKronecker (hermUnit (Fin 2)) (pauliSingleState κ (!s)) := by
    rw [sub_eq_iff_eq_add, ← hermKronecker_add_right, ← sub_eq_iff_eq_add.mp
      (hermUnit_sub_pauliSingleState κ s), hermKronecker_unit]
  rw [hsub]
  exact hermKronecker_mem_hermPsdCone (hermUnit_mem_hermPsdCone (Fin 2))
    (pauliSingleState_mem_hermPsdCone κ (!s))

/-- Same-axis quantum distinguishability: any two distinct states in $\Omega[12]$ sharing the same
Pauli axis `idx₁.1 = idx₂.1` are perfectly distinguishable by a local quantum projector in
`quantumTheory (Fin 2 × Fin 2)`. -/
theorem omega12State_quantumDistinguishable_same_axis {idx₁ idx₂ : Omega12Idx}
    (hκ : idx₁.1 = idx₂.1) (hne : idx₁ ≠ idx₂) :
    ∃ E : Matrix.HermFrobenius (Fin 2 × Fin 2),
      (quantumTheory (Fin 2 × Fin 2)).IsEffect E ∧
        ⟪E, omega12State idx₁⟫_ℝ = 1 ∧
        ⟪E, omega12State idx₂⟫_ℝ = 0 := by
  rcases idx₁ with ⟨κ, a₁, b₁⟩
  rcases idx₂ with ⟨κ₂, a₂, b₂⟩
  dsimp only at hκ
  subst hκ
  by_cases ha : a₁ = a₂
  · subst ha
    have hb : b₁ ≠ b₂ := fun hb => hne (by rw [hb])
    refine ⟨hermKronecker (hermUnit (Fin 2)) (pauliSingleState κ b₁),
      hermKronecker_unit_pauli_isQuantumEffect κ b₁, ?_, ?_⟩
    · rw [omega12State_def, inner_hermKronecker, inner_pauliSingleState]
      simp [pauliSingleState_def]
    · rw [omega12State_def, inner_hermKronecker, inner_pauliSingleState]
      simp [hb, pauliSingleState_def]
  · refine ⟨hermKronecker (pauliSingleState κ a₁) (hermUnit (Fin 2)),
      hermKronecker_pauli_unit_isQuantumEffect κ a₁, ?_, ?_⟩
    · rw [omega12State_def, inner_hermKronecker, inner_pauliSingleState]
      simp [pauliSingleState_def]
    · rw [omega12State_def, inner_hermKronecker, inner_pauliSingleState]
      simp [ha, pauliSingleState_def]

/-- Non-orthogonal cross-axis states $\omega_{xx}$ and $\omega_{zz}$ have nonzero matrix product
and therefore cannot be perfectly distinguished in `quantumTheory (Fin 2 × Fin 2)`. -/
theorem not_quantum_distinguishable_omega_xx_zz :
    (omega12State (.x, true, true)).toMatrix * (omega12State (.z, true, true)).toMatrix ≠ 0 ∧
      ¬ ∃ E : Matrix.HermFrobenius (Fin 2 × Fin 2),
        (quantumTheory (Fin 2 × Fin 2)).IsEffect E ∧
          ⟪E, omega12State (.x, true, true)⟫_ℝ = 1 ∧
          ⟪E, omega12State (.z, true, true)⟫_ℝ = 0 := by
  have hmul_ne :
      (omega12State (.x, true, true)).toMatrix *
        (omega12State (.z, true, true)).toMatrix ≠ 0 := by
    intro hzero
    have hentry := congrFun (congrFun hzero (0, 0)) (0, 0)
    rw [omega12State_def, omega12State_def, toMatrix_hermKronecker, toMatrix_hermKronecker,
      ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply] at hentry
    simp only [pauliSingleState_def, toMatrix_hermBlochState, blochState_def, blochMatrix_apply,
      pauliBlochVec_x, pauliBlochVec_z, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at hentry
    norm_num at hentry
  refine ⟨hmul_ne, ?_⟩
  rintro ⟨E, hE, h1, h0⟩
  have hdens : ∀ idx : Omega12Idx, (omega12State idx).toMatrix.IsDensityMatrix := by
    intro idx
    rw [← quantumTheory_isNormalizedState_iff, StateEffectSpace.isNormalizedState_iff,
      quantumTheory_stateCone, quantumTheory_unit]
    have hnorm := ((sepTheory (Fin 2) (Fin 2)).isNormalizedState_iff _).mp
      (omega12State_isNormalizedState idx)
    rw [sepTheory_stateCone, sepTheory_unit] at hnorm
    exact ⟨sepProperCone_le_hermPsdCone (Fin 2) (Fin 2) hnorm.1, hnorm.2⟩
  obtain ⟨hE_psd, h1E_psd⟩ := quantumTheory_isEffect_iff.mp hE
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul] at h1 h0
  exact hmul_ne (quantum_pairwiseDistinguishable_mul_eq_zero
    (hdens (.x, true, true)) (hdens (.z, true, true)) hE_psd h1E_psd h1 h0)

/-- All 12 product states in $\Omega[12]$ (`omega12State`) are pairwise perfectly distinguishable
in `sepTheory (Fin 2) (Fin 2)`. -/
theorem omega12State_isPairwiseDistinguishable :
    (sepTheory (Fin 2) (Fin 2)).IsPairwiseDistinguishable omega12State := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff]
  refine ⟨omega12State_isNormalizedState, fun idx₁ idx₂ hne => ?_⟩
  by_cases hκ : idx₁.1 = idx₂.1
  · obtain ⟨E, hE, h1, h0⟩ := omega12State_quantumDistinguishable_same_axis hκ hne
    exact ⟨E, sepTheory_isEffect_of_quantumTheory hE, h1, h0⟩
  · obtain ⟨U₁, U₂, k, hmeas, h1, h0⟩ := omega12State_distinguishable_cross_axis hκ
    have hk_eff := ((StateEffectSpace.isMeasurement_iff _ _).mp hmeas).1 k
    exact ⟨table1Measurement U₁ U₂ k, hk_eff, h1, h0⟩

/-- The `Fin 12`-indexed ensemble `omega12Fin` is pairwise perfectly distinguishable in
`sepTheory (Fin 2) (Fin 2)`. -/
theorem omega12Fin_isPairwiseDistinguishable :
    (sepTheory (Fin 2) (Fin 2)).IsPairwiseDistinguishable omega12Fin := by
  rw [omega12Fin_def]
  exact omega12State_isPairwiseDistinguishable.comp_injective omega12Equiv.injective

/-! ### 2. Two $SEP$-bits vs. three and four qubits in $\mathcal{P}_D^{[12]}$ -/

/-- Two $SEP$-bits (`sepTheory (Fin 2) (Fin 2)`) suffice to win the 12-message pairwise
distinguishability game $\mathcal{P}_D^{[12]}$ perfectly. -/
theorem theo1_two_sepBits_win_twelve : CanWinPairwiseGameN (sepTheory (Fin 2) (Fin 2)) 12 :=
  (prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable _ 12).mpr
    ⟨omega12Fin, omega12Fin_isPairwiseDistinguishable⟩

/-- Three qubits under quantum composition cannot win the 12-message pairwise distinguishability
game $\mathcal{P}_D^{[12]}$ perfectly. -/
theorem theo1_three_qubits_cannot_win_twelve :
    ¬ CanWinPairwiseGameN (nQubitQuantumTheory 3) 12 :=
  prop2_quantum_cannot_win_gt_two_pow (by norm_num : 2 ^ 3 < 12)

/-- Four qubits under quantum composition win the 12-message pairwise distinguishability game
$\mathcal{P}_D^{[12]}$ perfectly. -/
theorem theo1_four_qubits_win_twelve : CanWinPairwiseGameN (nQubitQuantumTheory 4) 12 :=
  (prop2_quantum_canWin_iff 4 12).mpr (by norm_num)

/-- Exact qubit threshold and two-$SEP$-bit advantage for $\mathcal{P}_D^{[12]}$: communicating
`k` qubits under quantum composition wins $\mathcal{P}_D^{[12]}$ perfectly if and only if
`4 ≤ k`, whereas two $SEP$-bits already suffice. -/
theorem theo1_twelve_message_game :
    (∀ k : ℕ, CanWinPairwiseGameN (nQubitQuantumTheory k) 12 ↔ 4 ≤ k) ∧
      CanWinPairwiseGameN (sepTheory (Fin 2) (Fin 2)) 12 := by
  refine ⟨fun k => ?_, theo1_two_sepBits_win_twelve⟩
  rw [prop2_quantum_canWin_iff]
  constructor
  · intro h12
    by_contra hk
    have hpow : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow
    omega
  · intro hk
    have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

/-! ### 3. Exact information dimension $12$ and dimension mismatch -/

/-- Operational (measurement) dimension of two $SEP$-bits equals `4`. -/
theorem twoSepBits_hasOperationalDim_four :
    (sepTheory (Fin 2) (Fin 2)).HasOperationalDim 4 := by
  simpa using sepTheory_hasOperationalDim (Fin 2) (Fin 2)

/-- The operational dimension `(sepTheory (Fin 2) (Fin 2)).operationalDim` equals `4`. -/
theorem twoSepBits_operationalDim_eq_four :
    (sepTheory (Fin 2) (Fin 2)).operationalDim = 4 :=
  twoSepBits_hasOperationalDim_four.operationalDim_eq

/-- Six-dimensional Bloch pair vector $N = (\hat{n}^A, \hat{n}^B)^T \in \mathbb{R}^6$. -/
def blochPair6 (nA nB : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![nA 0, nA 1, nA 2, nB 0, nB 1, nB 2]

/-- Definitional formula for `blochPair6`. -/
theorem blochPair6_def (nA nB : Fin 3 → ℝ) :
    blochPair6 nA nB = WithLp.toLp 2 ![nA 0, nA 1, nA 2, nB 0, nB 1, nB 2] := by
  rfl

/-- Euclidean inner product of two `blochPair6` vectors equals the sum of their single-qubit
Bloch dot products. -/
theorem inner_blochPair6 (n₁A n₁B n₂A n₂B : Fin 3 → ℝ) :
    ⟪blochPair6 n₁A n₁B, blochPair6 n₂A n₂B⟫_ℝ = n₁A ⬝ᵥ n₂A + n₁B ⬝ᵥ n₂B := by
  simp only [blochPair6, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- For unit Bloch vectors $\hat{n}^A, \hat{n}^B \in S^2$, `blochPair6 nA nB` is nonzero. -/
theorem blochPair6_ne_zero {nA nB : Fin 3 → ℝ} (hnA : nA ⬝ᵥ nA = 1) (hnB : nB ⬝ᵥ nB = 1) :
    blochPair6 nA nB ≠ 0 := by
  intro h0
  have hinner : ⟪blochPair6 nA nB, blochPair6 nA nB⟫_ℝ = 2 := by
    rw [inner_blochPair6, hnA, hnB]
    norm_num
  rw [h0, inner_zero_left] at hinner
  norm_num at hinner

/-- Pure-product Bloch overlap bound in `sepTheory (Fin 2) (Fin 2)`: if a two-qubit $SEP$ effect
distinguishes pure product Bloch states $(\hat{n}_1^A, \hat{n}_1^B)$ and
$(\hat{n}_2^A, \hat{n}_2^B)$, then
$\mathrm{tr}(\rho_1^A \rho_2^A) + \mathrm{tr}(\rho_1^B \rho_2^B) \le 1$ and
$\hat{n}_1^A \cdot \hat{n}_2^A + \hat{n}_1^B \cdot \hat{n}_2^B \le 0$. -/
theorem sepEffect_pureBloch_overlap_bounds {E : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hE : (sepTheory (Fin 2) (Fin 2)).IsEffect E)
    {n₁A n₂A n₁B n₂B : Fin 3 → ℝ}
    (hn₁A : n₁A ⬝ᵥ n₁A = 1) (hn₂A : n₂A ⬝ᵥ n₂A = 1)
    (hn₁B : n₁B ⬝ᵥ n₁B = 1) (hn₂B : n₂B ⬝ᵥ n₂B = 1)
    (h1 : ⟪E, hermKronecker (hermBlochState n₁A) (hermBlochState n₁B)⟫_ℝ = 1)
    (h0 : ⟪E, hermKronecker (hermBlochState n₂A) (hermBlochState n₂B)⟫_ℝ = 0) :
    ((blochState n₁A * blochState n₂A).trace).re +
        ((blochState n₁B * blochState n₂B).trace).re ≤ 1 ∧
      n₁A ⬝ᵥ n₂A + n₁B ⬝ᵥ n₂B ≤ 0 := by
  obtain ⟨ψ₁, hψ₁, hbloch_ψ₁⟩ := exists_rankOne_of_blochState hn₁A
  obtain ⟨ψ₂, hψ₂, hbloch_ψ₂⟩ := exists_rankOne_of_blochState hn₂A
  obtain ⟨φ₁, hφ₁, hbloch_φ₁⟩ := exists_rankOne_of_blochState hn₁B
  obtain ⟨φ₂, hφ₂, hbloch_φ₂⟩ := exists_rankOne_of_blochState hn₂B
  have htr1 : ((E.toMatrix *
      (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ Matrix.vecMulVec φ₁ (star φ₁))).trace).re = 1 := by
    rw [hbloch_ψ₁, hbloch_φ₁, ← toMatrix_hermBlochState, ← toMatrix_hermBlochState,
      ← toMatrix_hermKronecker, ← Matrix.HermFrobenius.inner_eq_re_trace_mul, h1]
  have htr0 : ((E.toMatrix *
      (Matrix.vecMulVec ψ₂ (star ψ₂) ⊗ₖ Matrix.vecMulVec φ₂ (star φ₂))).trace).re = 0 := by
    rw [hbloch_ψ₂, hbloch_φ₂, ← toMatrix_hermBlochState, ← toMatrix_hermBlochState,
      ← toMatrix_hermKronecker, ← Matrix.HermFrobenius.inner_eq_re_trace_mul, h0]
  have hov := sepEffect_pureProduct_overlap_le_one hE hψ₁ hψ₂ hφ₁ hφ₂ htr1 htr0
  rw [norm_sq_dotProduct_eq_re_trace_blochState hbloch_ψ₁ hbloch_ψ₂,
    norm_sq_dotProduct_eq_re_trace_blochState hbloch_φ₁ hbloch_φ₂] at hov
  refine ⟨?_, by linarith⟩
  rw [re_trace_blochState_mul, re_trace_blochState_mul]
  exact hov

private lemma exists_pureBloch_minorant_of_dotProduct_le_one {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    ∃ (u : Fin 3 → ℝ) (c : ℝ),
      u ⬝ᵥ u = 1 ∧ 0 < c ∧
        hermBlochState v - c • hermBlochState u ∈ ProperCone.hermPsdCone (Fin 2) := by
  have hv_nonneg : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith
  by_cases hv0 : v ⬝ᵥ v = 0
  · have hv_eq : v = 0 := by
      have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hv0
      ext i
      fin_cases i <;> simp <;> nlinarith
    let u : Fin 3 → ℝ := ![1, 0, 0]
    let u' : Fin 3 → ℝ := ![-1, 0, 0]
    have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]
    have hu' : u' ⬝ᵥ u' ≤ 1 := by norm_num [u', dotProduct, Fin.sum_univ_three]
    refine ⟨u, 1 / 2, hu, by norm_num, ?_⟩
    have hsplit : hermBlochState v - (1 / 2 : ℝ) • hermBlochState u =
        (1 / 2 : ℝ) • hermBlochState u' := by
      rw [hv_eq, sub_eq_iff_eq_add]
      apply Matrix.HermFrobenius.toMatrix_injective
      simp only [map_add, map_smul, toMatrix_hermBlochState, blochState_def, ← blochMatrix_smul,
        ← blochMatrix_add]
      rw [blochMatrix_eq_iff]
      refine ⟨by norm_num, ?_⟩
      ext i
      fin_cases i <;> simp [u, u']
    rw [hsplit]
    exact (ProperCone.hermPsdCone (Fin 2)).smul_mem
      ((hermBlochState_mem_hermPsdCone_iff u').mpr hu') (by norm_num)
  · have hv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hv_nonneg (Ne.symm hv0)
    let r : ℝ := Real.sqrt (v ⬝ᵥ v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hv
    have hr_sq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_nonneg
    let u : Fin 3 → ℝ := r⁻¹ • v
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hr_sq]
      field_simp
    have hnu : (-u) ⬝ᵥ (-u) ≤ 1 := by
      rw [neg_dotProduct, dotProduct_neg, neg_neg, hu]
    refine ⟨u, (1 + r) / 2, hu, by linarith, ?_⟩
    have hsplit : hermBlochState v - ((1 + r) / 2) • hermBlochState u =
        ((1 - r) / 2) • hermBlochState (-u) := by
      rw [sub_eq_iff_eq_add]
      apply Matrix.HermFrobenius.toMatrix_injective
      simp only [map_add, map_smul, toMatrix_hermBlochState, blochState_def, ← blochMatrix_smul,
        ← blochMatrix_add]
      rw [blochMatrix_eq_iff]
      refine ⟨by ring, ?_⟩
      ext i
      simp only [u, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp
      ring
    rw [hsplit]
    exact (ProperCone.hermPsdCone (Fin 2)).smul_mem
      ((hermBlochState_mem_hermPsdCone_iff (-u)).mpr hnu) (by linarith)

private lemma exists_pureBloch_minorant_of_mem_hermPsdCone
    {A : Matrix.HermFrobenius (Fin 2)} (hA : A ∈ ProperCone.hermPsdCone (Fin 2)) (hAne : A ≠ 0) :
    ∃ (u : Fin 3 → ℝ) (c : ℝ),
      u ⬝ᵥ u = 1 ∧ 0 < c ∧
        A - c • hermBlochState u ∈ ProperCone.hermPsdCone (Fin 2) := by
  obtain ⟨a₀, va, hEq⟩ := exists_blochMatrix_of_isHermitian A.isHermitian_toMatrix
  have hpsd : 0 ≤ a₀ ∧ va ⬝ᵥ va ≤ a₀ ^ 2 := by
    have h := ProperCone.mem_hermPsdCone_iff.mp hA
    rwa [← hEq, posSemidef_blochMatrix_iff] at h
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha0
    apply hAne
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [← hEq, ha0]
    have hva0 : va = 0 := by
      have hle : va 0 * va 0 + va 1 * va 1 + va 2 * va 2 ≤ 0 := by
        simpa [ha0, dotProduct, Fin.sum_univ_three] using hpsd.2
      ext i
      fin_cases i <;> simp <;> nlinarith
    rw [hva0, map_zero, blochMatrix_def]
    simp
  have ha₀_pos : 0 < a₀ := lt_of_le_of_ne hpsd.1 ha₀_ne.symm
  let v : Fin 3 → ℝ := a₀⁻¹ • va
  have hv : v ⬝ᵥ v ≤ 1 := by
    have hinv_sq : 0 ≤ a₀⁻¹ ^ 2 := sq_nonneg a₀⁻¹
    have hmul := mul_le_mul_of_nonneg_left hpsd.2 hinv_sq
    have hlhs : a₀⁻¹ ^ 2 * (va ⬝ᵥ va) = v ⬝ᵥ v := by
      simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hrhs : a₀⁻¹ ^ 2 * a₀ ^ 2 = 1 := by
      field_simp
    linarith
  have hA_eq : A = (2 * a₀) • hermBlochState v := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [← hEq, map_smul, toMatrix_hermBlochState, blochState_def, ← blochMatrix_smul,
      blochMatrix_eq_iff]
    refine ⟨by ring, ?_⟩
    ext i
    simp only [v, Pi.smul_apply, smul_eq_mul]
    field_simp
  obtain ⟨u, c, hu, hc, hrem⟩ := exists_pureBloch_minorant_of_dotProduct_le_one hv
  refine ⟨u, 2 * a₀ * c, hu, by positivity, ?_⟩
  have hsub : A - (2 * a₀ * c) • hermBlochState u =
      (2 * a₀) • (hermBlochState v - c • hermBlochState u) := by
    rw [hA_eq, smul_sub, smul_smul]
  rw [hsub]
  exact (ProperCone.hermPsdCone (Fin 2)).smul_mem hrem (by linarith)

private lemma exists_pureProduct_minorant_of_mem_sepProperCone
    {X : Matrix.HermFrobenius (Fin 2 × Fin 2)} (hX : X ∈ sepProperCone (Fin 2) (Fin 2)) :
    X = 0 ∨
      ∃ (uA uB : Fin 3 → ℝ) (t : ℝ),
        uA ⬝ᵥ uA = 1 ∧ uB ⬝ᵥ uB = 1 ∧ 0 < t ∧
          X - t • hermKronecker (hermBlochState uA) (hermBlochState uB) ∈
            sepProperCone (Fin 2) (Fin 2) := by
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  let K : ConvexCone ℝ (Matrix.HermFrobenius (Fin 2 × Fin 2)) := {
    carrier := {Z | Z ∈ sepProperCone (Fin 2) (Fin 2) ∧
      (Z = 0 ∨ ∃ (uA uB : Fin 3 → ℝ) (t : ℝ),
        uA ⬝ᵥ uA = 1 ∧ uB ⬝ᵥ uB = 1 ∧ 0 < t ∧
          Z - t • hermKronecker (hermBlochState uA) (hermBlochState uB) ∈
            sepProperCone (Fin 2) (Fin 2))}
    smul_mem' := fun c hc Z hZ => by
      refine ⟨(sepProperCone (Fin 2) (Fin 2)).smul_mem hZ.1 hc.le, ?_⟩
      rcases hZ.2 with rfl | ⟨uA, uB, t, huA, huB, ht, hrem⟩
      · exact Or.inl (smul_zero c)
      · refine Or.inr ⟨uA, uB, c * t, huA, huB, mul_pos hc ht, ?_⟩
        have heq : c • Z - (c * t) • hermKronecker (hermBlochState uA) (hermBlochState uB) =
            c • (Z - t • hermKronecker (hermBlochState uA) (hermBlochState uB)) := by
          rw [mul_smul, smul_sub]
        rw [heq]
        exact (sepProperCone (Fin 2) (Fin 2)).smul_mem hrem hc.le
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      refine ⟨(sepProperCone (Fin 2) (Fin 2)).add_mem hZ₁.1 hZ₂.1, ?_⟩
      rcases hZ₁.2 with rfl | ⟨uA, uB, t, huA, huB, ht, hrem⟩
      · simpa using hZ₂.2
      · refine Or.inr ⟨uA, uB, t, huA, huB, ht, ?_⟩
        have heq : Z₁ + Z₂ - t • hermKronecker (hermBlochState uA) (hermBlochState uB) =
            (Z₁ - t • hermKronecker (hermBlochState uA) (hermBlochState uB)) + Z₂ := by
          abel
        rw [heq]
        exact (sepProperCone (Fin 2) (Fin 2)).add_mem hrem hZ₂.1
  }
  refine (ConvexCone.hull_min (C := K) ?_ hX).2
  rintro _ ⟨A, hA, B, hB, rfl⟩
  refine ⟨mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hA hB), ?_⟩
  by_cases hA0 : A = 0
  · exact Or.inl (by rw [hA0, hermKronecker_zero_left])
  by_cases hB0 : B = 0
  · exact Or.inl (by rw [hB0, hermKronecker_zero_right])
  obtain ⟨uA, cA, huA, hcA, hremA⟩ := exists_pureBloch_minorant_of_mem_hermPsdCone hA hA0
  obtain ⟨uB, cB, huB, hcB, hremB⟩ := exists_pureBloch_minorant_of_mem_hermPsdCone hB hB0
  refine Or.inr ⟨uA, uB, cA * cB, huA, huB, mul_pos hcA hcB, ?_⟩
  have hPA : cA • hermBlochState uA ∈ ProperCone.hermPsdCone (Fin 2) :=
    (ProperCone.hermPsdCone (Fin 2)).smul_mem
      ((hermBlochState_mem_hermPsdCone_iff uA).mpr huA.le) hcA.le
  have hsplit : hermKronecker A B -
      (cA * cB) • hermKronecker (hermBlochState uA) (hermBlochState uB) =
      hermKronecker (cA • hermBlochState uA) (B - cB • hermBlochState uB) +
        hermKronecker (A - cA • hermBlochState uA) B := by
    have hA_sum : A = cA • hermBlochState uA + (A - cA • hermBlochState uA) := by abel
    have hB_sum : B = cB • hermBlochState uB + (B - cB • hermBlochState uB) := by abel
    conv_lhs => rw [hA_sum, hermKronecker_add_left]
    conv_lhs => enter [1, 1, 2]; rw [hB_sum]
    rw [hermKronecker_add_right, hermKronecker_smul_left, hermKronecker_smul_right, smul_smul]
    abel
  rw [hsplit]
  exact (sepProperCone (Fin 2) (Fin 2)).add_mem
    (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hPA hremB))
    (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone hremA hB))

private lemma inner_eq_zero_of_minorant {E X P : Matrix.HermFrobenius (Fin 2 × Fin 2)} {t : ℝ}
    (hE : (sepTheory (Fin 2) (Fin 2)).IsEffect E)
    (hP : P ∈ sepProperCone (Fin 2) (Fin 2))
    (hrem : X - t • P ∈ sepProperCone (Fin 2) (Fin 2))
    (ht : 0 < t) (hEX : ⟪E, X⟫_ℝ = 0) :
    ⟪E, P⟫_ℝ = 0 := by
  have hEP_nonneg : 0 ≤ ⟪E, P⟫_ℝ := by
    refine (sepTheory (Fin 2) (Fin 2)).inner_nonneg_of_isEffect hE ?_
    rwa [sepTheory_stateCone]
  have hrem_nonneg : 0 ≤ ⟪E, X - t • P⟫_ℝ := by
    refine (sepTheory (Fin 2) (Fin 2)).inner_nonneg_of_isEffect hE ?_
    rwa [sepTheory_stateCone]
  rw [inner_sub_right, inner_smul_right, hEX, zero_sub] at hrem_nonneg
  nlinarith

private lemma inner_eq_one_of_minorant {E X P : Matrix.HermFrobenius (Fin 2 × Fin 2)} {t : ℝ}
    (hE : (sepTheory (Fin 2) (Fin 2)).IsEffect E)
    (hX_norm : (sepTheory (Fin 2) (Fin 2)).IsNormalizedState X)
    (hP_norm : (sepTheory (Fin 2) (Fin 2)).IsNormalizedState P)
    (hrem : X - t • P ∈ sepProperCone (Fin 2) (Fin 2))
    (ht : 0 < t) (hEX : ⟪E, X⟫_ℝ = 1) :
    ⟪E, P⟫_ℝ = 1 := by
  let E' := (sepTheory (Fin 2) (Fin 2)).unit - E
  have hE' : (sepTheory (Fin 2) (Fin 2)).IsEffect E' :=
    ((sepTheory (Fin 2) (Fin 2)).isEffect_unit_sub_iff E).mpr hE
  have hX_u := ((sepTheory (Fin 2) (Fin 2)).isNormalizedState_iff X).mp hX_norm
  have hP_u := ((sepTheory (Fin 2) (Fin 2)).isNormalizedState_iff P).mp hP_norm
  have hP_cone : P ∈ sepProperCone (Fin 2) (Fin 2) := by
    simpa [sepTheory_stateCone] using hP_u.1
  have hE'X : ⟪E', X⟫_ℝ = 0 := by
    rw [inner_sub_left, hX_u.2, hEX, sub_self]
  have hE'P : ⟪E', P⟫_ℝ = 0 := inner_eq_zero_of_minorant hE' hP_cone hrem ht hE'X
  rw [inner_sub_left, hP_u.2] at hE'P
  linarith

/-- Any pairwise perfectly distinguishable family of normalized states in
`sepTheory (Fin 2) (Fin 2)` has cardinality at most `12`. -/
theorem twoSepBits_card_pairwiseDistinguishable_le_twelve (N : ℕ)
    (ω : Fin N → Matrix.HermFrobenius (Fin 2 × Fin 2))
    (hω : (sepTheory (Fin 2) (Fin 2)).IsPairwiseDistinguishable ω) :
    N ≤ 12 := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff] at hω
  obtain ⟨hnorm, hpair⟩ := hω
  have hex : ∀ i : Fin N, ∃ (uA uB : Fin 3 → ℝ) (t : ℝ),
      uA ⬝ᵥ uA = 1 ∧ uB ⬝ᵥ uB = 1 ∧ 0 < t ∧
        ω i - t • hermKronecker (hermBlochState uA) (hermBlochState uB) ∈
          sepProperCone (Fin 2) (Fin 2) := by
    intro i
    have hi := ((sepTheory (Fin 2) (Fin 2)).isNormalizedState_iff (ω i)).mp (hnorm i)
    have hi_cone : ω i ∈ sepProperCone (Fin 2) (Fin 2) := by
      simpa [sepTheory_stateCone] using hi.1
    rcases exists_pureProduct_minorant_of_mem_sepProperCone hi_cone with h0 | hex_i
    · exfalso
      have h1 := hi.2
      rw [h0, inner_zero_right] at h1
      norm_num at h1
    · exact hex_i
  choose uA uB t huA huB ht hrem using hex
  let P : Fin N → Matrix.HermFrobenius (Fin 2 × Fin 2) :=
    fun i => hermKronecker (hermBlochState (uA i)) (hermBlochState (uB i))
  have hP_cone : ∀ i : Fin N, P i ∈ sepProperCone (Fin 2) (Fin 2) := fun i =>
    mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone
      ((hermBlochState_mem_hermPsdCone_iff (uA i)).mpr (huA i).le)
      ((hermBlochState_mem_hermPsdCone_iff (uB i)).mpr (huB i).le))
  have hP_norm : ∀ i : Fin N, (sepTheory (Fin 2) (Fin 2)).IsNormalizedState (P i) := fun i => by
    rw [StateEffectSpace.isNormalizedState_iff, sepTheory_stateCone, sepTheory_unit]
    refine ⟨hP_cone i, ?_⟩
    dsimp only [P]
    rw [← hermKronecker_unit, inner_hermKronecker, inner_hermUnit_hermBlochState,
      inner_hermUnit_hermBlochState, mul_one]
  let f : Fin N → EuclideanSpace ℝ (Fin 6) := fun i => blochPair6 (uA i) (uB i)
  have hf_ne : ∀ i : Fin N, f i ≠ 0 := fun i => blochPair6_ne_zero (huA i) (huB i)
  have hf_nonpos : InnerProductSpace.IsPairwiseNonposInner f := by
    rw [InnerProductSpace.isPairwiseNonposInner_iff]
    intro i j hij
    obtain ⟨E, hE, hEi, hEj⟩ := hpair hij
    have hEPi : ⟪E, P i⟫_ℝ = 1 :=
      inner_eq_one_of_minorant hE (hnorm i) (hP_norm i) (hrem i) (ht i) hEi
    have hEPj : ⟪E, P j⟫_ℝ = 0 :=
      inner_eq_zero_of_minorant hE (hP_cone j) (hrem j) (ht j) hEj
    have hdot := (sepEffect_pureBloch_overlap_bounds hE (huA i) (huA j) (huB i) (huB j)
      hEPi hEPj).2
    dsimp only [f]
    rw [inner_blochPair6]
    exact hdot
  have hcard := InnerProductSpace.card_le_two_mul_finrank_of_pairwise_inner_nonpos hf_ne hf_nonpos
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-- Exact information dimension of two $SEP$-bits:
$\mathcal{I}(\mathbb{C}^2 \otimes_{\min} \mathbb{C}^2) = 12$. -/
theorem twoSepBits_hasInformationDim_twelve :
    (sepTheory (Fin 2) (Fin 2)).HasInformationDim 12 := by
  rw [StateEffectSpace.hasInformationDim_iff]
  exact ⟨⟨omega12Fin, omega12Fin_isPairwiseDistinguishable⟩,
    twoSepBits_card_pairwiseDistinguishable_le_twelve⟩

/-- Value of `(sepTheory (Fin 2) (Fin 2)).informationDim` is `12`. -/
theorem twoSepBits_informationDim_eq_twelve :
    (sepTheory (Fin 2) (Fin 2)).informationDim = 12 :=
  twoSepBits_hasInformationDim_twelve.informationDim_eq

/-- Strict dimension mismatch for two $SEP$-bits: `sepTheory (Fin 2) (Fin 2)` has operational
(measurement) dimension `4` and information dimension `12`, so its operational dimension is
strictly smaller than its information dimension. -/
theorem coro1_two_sepBits_dimension_mismatch :
    (sepTheory (Fin 2) (Fin 2)).operationalDim = 4 ∧
      (sepTheory (Fin 2) (Fin 2)).informationDim = 12 ∧
      (sepTheory (Fin 2) (Fin 2)).operationalDim <
        (sepTheory (Fin 2) (Fin 2)).informationDim := by
  rw [twoSepBits_operationalDim_eq_four, twoSepBits_informationDim_eq_twelve]
  exact ⟨rfl, rfl, by omega⟩

/-- Exact pairwise-game capacity of two $SEP$-bits: the game $\mathcal{P}_D^{[n]}$ can be won
perfectly using `sepTheory (Fin 2) (Fin 2)` if and only if $n \le 12$. -/
theorem lemma1_two_sepBits_canWin_iff (n : ℕ) :
    CanWinPairwiseGameN (sepTheory (Fin 2) (Fin 2)) n ↔ n ≤ 12 :=
  prop1_canWinPairwiseGameN_iff_le_of_hasInformationDim twoSepBits_hasInformationDim_twelve n

/-- No-go bound for two $SEP$-bits: for $n > 12$, the game $\mathcal{P}_D^{[n]}$ cannot be won
perfectly by communicating states of the composite system
$\mathbb{C}^2 \otimes_{\min} \mathbb{C}^2$. -/
theorem lemma1_two_sepBits_cannot_win_gt_twelve {n : ℕ} (hn : 12 < n) :
    ¬ CanWinPairwiseGameN (sepTheory (Fin 2) (Fin 2)) n := by
  rw [lemma1_two_sepBits_canWin_iff]
  omega

end Papers.arxiv_2107_08675
