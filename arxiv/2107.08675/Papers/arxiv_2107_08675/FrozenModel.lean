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

public import Papers.arxiv_2107_08675.TwoSepBits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toy Frozen Composition $\otimes_{\min} + NP$, $\Omega[5]$, and CHSH Bell Nonlocality

Formalizes the two-qubit frozen composition $\otimes_{\min} + NP$ of Naik *et al.*
(`arXiv:2107.08675v2`), its time-like advantage in $\mathcal{P}_D^{[5]}$, and its space-like CHSH
Bell nonlocality under standard Lean axioms (`singletState`, `frozenTheory`, `omega5State`,
`blochBinaryMeas`, `abs_chshValue_le_two_of_mem_sepTheory`, `chshValue_singletState_tsirelson`).

## Main declarations

- `singletVec`, `singletState`, `frozenDiscardedEffect`, `singletState_not_mem_sepProperCone`,
  `frozenTheory`, `singletNegativeEffects`, `frozenTheory_effectCone_eq_diff`,
  `frozenDiscardedEffect_discarded_in_frozenTheory`, `tripletPlusState`,
  `frozenTheory_stateCone_strict_between`, `hermUnitaryConj_kronecker_self_singletState`,
  `symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory`,
  `table1Measurement_symm_isMeasurement_frozenTheory`,
  `table1Measurement_id_isMeasurement_frozenTheory`,
  `not_table1Measurement_B1x_isMeasurement_frozenTheory`, `omega5Idx`, `omega5State`,
  `omega5State_isPairwiseDistinguishable`, `frozenTheory_canWin_five`,
  `frozenTheory_stronger_timelike_than_two_qubits`, `hermPauli`, `blochBinaryMeas`,
  `blochBinaryMeas_isMeasurement`, `hermKronecker_isEffect_frozenTheory`,
  `kronecker_isMeasurement_quantumTheory`, `kronecker_isMeasurement_sepTheory`,
  `kronecker_isMeasurement_frozenTheory`, `chshCorrelator`, `chshValue`,
  `abs_chshValue_le_two_of_mem_sepTheory`, `chshValue_singletState_tsirelson`,
  `frozenTheory_allows_chsh_nonlocality`, `dualFrozenTheory`, `dualFrozenTheory_stateCone`,
  `dualFrozenTheory_unit`, `dualFrozenTheory_stateCone_strict_between`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`), Fig. 1(c) (lines
  192–212), Supplemental lines 690–693, Table I (``), and Table II (``,
  Row 4 and caption).

## Formalization notes

- `Manuscript.tex` line 693 (`arXiv:2107.08675v2`) states that *"all the measurements listed in
  Table I will not be allowed anymore"* in the frozen model. Under a literal universal reading ("no
  Table I measurement remains valid"), that claim fails: symmetric Table I measurements
  `table1Measurement V V`—including `{E_1, E_2}` itself (`table1Measurement 1 1`)—remain valid
  in `frozenTheory` (`table1Measurement_id_isMeasurement_frozenTheory`,
  `table1Measurement_symm_isMeasurement_frozenTheory`). Under the intended reading (*"not all
  Table I measurements remain allowed"*), asymmetric Table I measurements involving
  `frozenDiscardedEffect` are disallowed (`not_table1Measurement_B1x_isMeasurement_frozenTheory`).
-/

public section
noncomputable section
namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Singlet state $\ket{\psi^-}\bra{\psi^-}$ and entanglement witness -/

/-- Two-qubit antisymmetric singlet vector $\frac{1}{\sqrt{2}}(\ket{01} - \ket{10})$. -/
def singletVec : Fin 2 × Fin 2 → ℂ := fun p =>
  match p with | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ) | (1, 0) => -(((Real.sqrt 2)⁻¹ : ℝ)) | _ => 0

/-- Definitional unfolding of `singletVec`. -/
theorem singletVec_def : singletVec = fun p : Fin 2 × Fin 2 =>
    match p with | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ) | (1, 0) => -(((Real.sqrt 2)⁻¹ : ℝ)) | _ => 0 :=
  by rfl

/-- `singletVec` has unit Euclidean norm (`star singletVec ⬝ᵥ singletVec = 1`). -/
theorem dotProduct_singletVec_self : star singletVec ⬝ᵥ singletVec = 1 := by
  refine Complex.ext ?_ (by simp [singletVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two])
  simp only [singletVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    RCLike.star_def, map_neg, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    Complex.one_re]
  ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Bundled rank-one singlet projector $\ket{\psi^-}\bra{\psi^-}$. -/
def singletState : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 singletVec)

/-- Underlying matrix of `singletState` is `Matrix.vecMulVec singletVec (star singletVec)`. -/
@[simp] theorem toMatrix_singletState :
    singletState.toMatrix = Matrix.vecMulVec singletVec (star singletVec) :=
  Matrix.HermFrobenius.toMatrix_outerSelf (WithLp.toLp 2 singletVec)

/-- `singletState` lies in `ProperCone.hermPsdCone (Fin 2 × Fin 2)`. -/
theorem singletState_mem_hermPsdCone : singletState ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) :=
  ProperCone.mem_hermPsdCone_iff.mpr (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf _)

private lemma inner_singletState_right (X : Matrix.HermFrobenius (Fin 2 × Fin 2)) :
    ⟪X, singletState⟫_ℝ = (star singletVec ⬝ᵥ X.toMatrix.mulVec singletVec).re :=
  Matrix.HermFrobenius.inner_outerSelf_eq X (WithLp.toLp 2 singletVec)

/-- `singletState` has unit trace (`⟪hermUnit (Fin 2 × Fin 2), singletState⟫_ℝ = 1`). -/
@[simp] theorem inner_hermUnit_singletState : ⟪hermUnit (Fin 2 × Fin 2), singletState⟫_ℝ = 1 := by
  rw [inner_singletState_right, toMatrix_hermUnit, Matrix.one_mulVec, dotProduct_singletVec_self]
  rfl

/-- `singletState` is a normalized state of `quantumTheory (Fin 2 × Fin 2)`. -/
theorem singletState_isNormalizedState_quantumTheory :
    (quantumTheory (Fin 2 × Fin 2)).IsNormalizedState singletState := by
  rw [StateEffectSpace.isNormalizedState_iff, quantumTheory_stateCone, quantumTheory_unit]
  exact ⟨singletState_mem_hermPsdCone, inner_hermUnit_singletState⟩

/-- Block-positive $SEP$ effect $(I_2 \otimes B_1^x) E_2 (I_2 \otimes (B_1^x)^\dagger)$ witnessing
entanglement of `singletState` and discarded in `frozenTheory`. -/
def frozenDiscardedEffect : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  hermUnitaryConj (kroneckerUnitary 1 unitaryB1x) sepBaseE2

/-- Definitional unfolding of `frozenDiscardedEffect`. -/
theorem frozenDiscardedEffect_def :
    frozenDiscardedEffect = hermUnitaryConj (kroneckerUnitary 1 unitaryB1x) sepBaseE2 := by rfl

/-- `frozenDiscardedEffect` lies in `maxSepProperCone (Fin 2) (Fin 2)`. -/
theorem frozenDiscardedEffect_mem_maxSepProperCone :
    frozenDiscardedEffect ∈ maxSepProperCone (Fin 2) (Fin 2) :=
  hermUnitaryConj_kronecker_mem_maxSepProperCone 1 unitaryB1x sepBaseE2_mem_maxSepProperCone

private lemma star_unitaryB1x : star unitaryB1x = unitaryB1x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_unitaryB1x]

/-- `frozenDiscardedEffect` is a valid effect of `sepTheory (Fin 2) (Fin 2)`. -/
theorem frozenDiscardedEffect_isEffect_sepTheory :
    (sepTheory (Fin 2) (Fin 2)).IsEffect frozenDiscardedEffect := by
  have hmeas := localUnitaryConj_sepMeasurement_isMeasurement (1 : Matrix.unitaryGroup (Fin 2) ℂ)
    unitaryB1x sepBaseMeasurement_isMeasurement
  simpa [frozenDiscardedEffect, star_unitaryB1x] using
    ((StateEffectSpace.isMeasurement_iff _ _).mp hmeas).1 1

/-- Exact negative pairing `⟪singletState, frozenDiscardedEffect⟫_ℝ = -1 / 2`. -/
theorem inner_singletState_frozenDiscardedEffect :
    ⟪singletState, frozenDiscardedEffect⟫_ℝ = -1 / 2 := by
  rw [real_inner_comm, inner_singletState_right]
  simp [frozenDiscardedEffect, toMatrix_hermUnitaryConj, coe_kroneckerUnitary, coe_unitaryB1x,
    toMatrix_sepBaseE2, sepBaseE2Matrix_apply, singletVec, dotProduct, Matrix.mulVec,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `singletState` is entangled (`singletState ∉ sepProperCone (Fin 2) (Fin 2)`). -/
theorem singletState_not_mem_sepProperCone : singletState ∉ sepProperCone (Fin 2) (Fin 2) :=
  fun h => by linarith [mem_maxSepProperCone_iff.mp frozenDiscardedEffect_mem_maxSepProperCone h,
    inner_singletState_frozenDiscardedEffect]

/-! ### 2. Frozen model `frozenTheory` ($\otimes_{\min} + NP$) and strict cone inclusions -/

/-- Two-qubit frozen composition `frozenTheory` ($\otimes_{\min} + NP$), adjoining `singletState`
to `sepProperCone (Fin 2) (Fin 2)` and discarding negative-singlet-expectation $SEP$ effects. -/
def frozenTheory : StateEffectSpace (Matrix.HermFrobenius (Fin 2 × Fin 2)) :=
  intermediateSepTheory (Fin 2) (Fin 2) {singletState} (Set.singleton_subset_iff.mpr
    (hermPsdCone_le_maxSepProperCone _ _ singletState_mem_hermPsdCone))

/-- State cone of `frozenTheory`. -/
@[simp] theorem frozenTheory_stateCone :
    frozenTheory.stateCone = intermediateSepCone (Fin 2) (Fin 2) {singletState} := by
  rw [frozenTheory, intermediateSepTheory_stateCone]

/-- Unit effect of `frozenTheory` is `hermUnit (Fin 2 × Fin 2)`. -/
@[simp] theorem frozenTheory_unit : frozenTheory.unit = hermUnit (Fin 2 × Fin 2) := by
  rw [frozenTheory, intermediateSepTheory_unit]

/-- Membership criterion for `frozenTheory.effectCone`. -/
theorem mem_frozenTheory_effectCone_iff {E : Matrix.HermFrobenius (Fin 2 × Fin 2)} :
    E ∈ frozenTheory.effectCone ↔
      E ∈ maxSepProperCone (Fin 2) (Fin 2) ∧ 0 ≤ ⟪singletState, E⟫_ℝ := by
  rw [frozenTheory, mem_intermediateSepTheory_effectCone_iff, Set.forall_mem_singleton]

/-- Dual characterization of membership in `frozenTheory.stateCone`. -/
theorem mem_frozenTheory_stateCone_iff {X : Matrix.HermFrobenius (Fin 2 × Fin 2)} :
    X ∈ frozenTheory.stateCone ↔
      ∀ E ∈ maxSepProperCone (Fin 2) (Fin 2), 0 ≤ ⟪singletState, E⟫_ℝ → 0 ≤ ⟪E, X⟫_ℝ := by
  change X ∈ (frozenTheory.stateCone : Set _) ↔ _; rw [frozenTheory_stateCone]
  change X ∈ intermediateSepCone (Fin 2) (Fin 2) {singletState} ↔ _
  rw [← ProperCone.innerDual_innerDual (intermediateSepCone (Fin 2) (Fin 2) {singletState}),
    ProperCone.mem_innerDual]
  exact ⟨fun h E hE hs => h (mem_innerDual_intermediateSepCone_iff.mpr ⟨hE, fun _ h' => h' ▸ hs⟩),
    fun h E hE => let ⟨h1, h2⟩ := mem_innerDual_intermediateSepCone_iff.mp hE; h E h1 (h2 _ rfl)⟩

/-- Set $\mathbb{E}_{\psi^-}$ of unnormalized $SEP$ effects with strictly negative expectation on
`singletState`. -/
def singletNegativeEffects : Set (Matrix.HermFrobenius (Fin 2 × Fin 2)) :=
  {E | E ∈ maxSepProperCone (Fin 2) (Fin 2) ∧ ⟪singletState, E⟫_ℝ < 0}

/-- Membership characterization for `singletNegativeEffects`. -/
@[simp] theorem mem_singletNegativeEffects_iff {E : Matrix.HermFrobenius (Fin 2 × Fin 2)} :
    E ∈ singletNegativeEffects ↔ E ∈ maxSepProperCone (Fin 2) (Fin 2) ∧ ⟪singletState, E⟫_ℝ < 0 :=
  Iff.rfl

/-- Effect-cone set identity $(V_{AB}^{\mathrm{frozen}})_+^\star =
(V_{AB}^{SEP})_+^\star \setminus \mathbb{E}_{\psi^-}$. -/
theorem frozenTheory_effectCone_eq_diff :
    (frozenTheory.effectCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) =
      (maxSepProperCone (Fin 2) (Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) \
        singletNegativeEffects := by
  ext E; simp only [SetLike.mem_coe, mem_frozenTheory_effectCone_iff, Set.mem_sdiff,
    mem_singletNegativeEffects_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hlt⟩ => not_lt_of_ge h2 hlt⟩,
    fun ⟨h1, h2⟩ => ⟨h1, not_lt.mp fun hlt => h2 ⟨h1, hlt⟩⟩⟩

/-- `singletState` is a valid normalized state of `frozenTheory`. -/
theorem singletState_isNormalizedState_frozenTheory : frozenTheory.IsNormalizedState singletState :=
  (StateEffectSpace.isNormalizedState_iff _ _).mpr
    ⟨mem_frozenTheory_stateCone_iff.mpr fun _ _ h => by rwa [real_inner_comm],
      frozenTheory_unit.symm ▸ inner_hermUnit_singletState⟩

/-- Multiplicativity of Kronecker product on unitary groups. -/
theorem kroneckerUnitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (U₁ U₂ : Matrix.unitaryGroup m ℂ) (V₁ V₂ : Matrix.unitaryGroup n ℂ) :
    kroneckerUnitary U₁ V₁ * kroneckerUnitary U₂ V₂ = kroneckerUnitary (U₁ * U₂) (V₁ * V₂) :=
  Subtype.ext (by simp [coe_kroneckerUnitary, Matrix.mul_kronecker_mul])

/-- Kronecker product of identity unitaries is the identity unitary. -/
theorem kroneckerUnitary_one (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    kroneckerUnitary (1 : Matrix.unitaryGroup m ℂ) (1 : Matrix.unitaryGroup n ℂ) = 1 :=
  Subtype.ext (by simp [coe_kroneckerUnitary])

/-- `frozenDiscardedEffect` distinguishes $(\omega_{zz}, \omega_{x\bar{x}})$ and
$(\omega_{zz}, \omega_{\bar{x}x})$ in `sepTheory (Fin 2) (Fin 2)`. -/
theorem frozenDiscardedEffect_distinguishes_table1 :
    ⟪frozenDiscardedEffect, omega12State (.z, true, true)⟫_ℝ = 1 ∧
      ⟪frozenDiscardedEffect, omega12State (.x, true, false)⟫_ℝ = 0 ∧
      ⟪frozenDiscardedEffect, omega12State (.x, false, true)⟫_ℝ = 0 := by
  have hB1x_sq : unitaryB1x * unitaryB1x = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_unitaryB1x, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hW : kroneckerUnitary (1 : Matrix.unitaryGroup (Fin 2) ℂ) unitaryB1x *
      kroneckerUnitary 1 unitaryB1x = 1 := by
    rw [kroneckerUnitary_mul, mul_one, hB1x_sq, kroneckerUnitary_one]
  have heval : ∀ κ s₁ s₂, ⟪frozenDiscardedEffect, omega12State (κ, s₁, s₂)⟫_ℝ =
      ⟪sepBaseE2, hermKronecker (pauliSingleState κ s₁)
        (hermUnitaryConj unitaryB1x (pauliSingleState κ s₂))⟫_ℝ := fun κ s₁ s₂ => by
    rw [frozenDiscardedEffect, ← inner_hermUnitaryConj (kroneckerUnitary 1 unitaryB1x),
      ← hermUnitaryConj_mul_eq, hW, hermUnitaryConj_one_eq, omega12State_def,
      hermUnitaryConj_kronecker_eq, hermUnitaryConj_one_eq]
  simp only [heval, hermUnitaryConj_unitaryB1x]; simp [pauliSingleState_def, eq_sepm_E2]

/-- `frozenDiscardedEffect` belongs to `singletNegativeEffects` and is disallowed in
`frozenTheory`. -/
theorem frozenDiscardedEffect_discarded_in_frozenTheory :
    frozenDiscardedEffect ∈ singletNegativeEffects ∧
      ¬ frozenTheory.IsEffect frozenDiscardedEffect :=
  ⟨⟨frozenDiscardedEffect_mem_maxSepProperCone,
      by rw [inner_singletState_frozenDiscardedEffect]; norm_num⟩, fun h => by
    rw [StateEffectSpace.isEffect_iff, mem_frozenTheory_effectCone_iff,
      inner_singletState_frozenDiscardedEffect] at h; linarith⟩

/-- Every separable operator lies in `frozenTheory.stateCone`. -/
theorem sepProperCone_le_frozenTheory_stateCone :
    (sepProperCone (Fin 2) (Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊆
      (frozenTheory.stateCone : Set _) := fun _ hX =>
  mem_frozenTheory_stateCone_iff.mpr fun _ hE _ => by
    rw [real_inner_comm]; exact mem_maxSepProperCone_iff.mp hE hX

/-- Every state in `frozenTheory.stateCone` is positive semidefinite. -/
theorem frozenTheory_stateCone_le_hermPsdCone :
    (frozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊆
      (ProperCone.hermPsdCone (Fin 2 × Fin 2) : Set _) := fun X hX => by
  rw [SetLike.mem_coe, ← ProperCone.innerDual_hermPsdCone (Fin 2 × Fin 2),
    ProperCone.mem_innerDual]
  exact fun Y hY => (mem_frozenTheory_stateCone_iff.mp hX) Y
    (hermPsdCone_le_maxSepProperCone _ _ hY)
    (ProperCone.inner_nonneg_of_mem_hermPsdCone singletState_mem_hermPsdCone hY)

/-- Strict inclusion $(V_{AB}^{SEP})_+ \subsetneq (V_{AB}^{\mathrm{frozen}})_+$. -/
theorem sepProperCone_ssubset_frozenTheory_stateCone :
    (sepProperCone (Fin 2) (Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
      (frozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) :=
  ⟨sepProperCone_le_frozenTheory_stateCone, fun hsub => singletState_not_mem_sepProperCone
    (hsub ((StateEffectSpace.isNormalizedState_iff _ _).mp
      singletState_isNormalizedState_frozenTheory).1)⟩

/-- Symmetric triplet vector $\ket{\psi^+} = \frac{1}{\sqrt{2}}(\ket{01} + \ket{10})$. -/
def tripletPlusVec : Fin 2 × Fin 2 → ℂ := fun p =>
  match p with | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ) | (1, 0) => ((Real.sqrt 2)⁻¹ : ℝ) | _ => 0

/-- Bundled rank-one triplet projector $\ket{\psi^+}\bra{\psi^+}$. -/
def tripletPlusState : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 tripletPlusVec)

/-- Definitional unfolding of `tripletPlusState`. -/
theorem tripletPlusState_def :
    tripletPlusState = Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 tripletPlusVec) := by rfl

/-- Exact expectation `⟪singletState, sepBaseE2⟫_ℝ = 1 / 2`. -/
theorem inner_singletState_sepBaseE2 : ⟪singletState, sepBaseE2⟫_ℝ = 1 / 2 := by
  rw [real_inner_comm, inner_singletState_right]
  simp [toMatrix_sepBaseE2, sepBaseE2Matrix_apply, singletVec, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Exact expectation `⟪singletState, sepBaseE1⟫_ℝ = 1 / 2`. -/
theorem inner_singletState_sepBaseE1 : ⟪singletState, sepBaseE1⟫_ℝ = 1 / 2 := by
  rw [eq_sub_of_add_eq sepBaseE1_add_sepBaseE2, inner_sub_right,
    real_inner_comm (hermUnit (Fin 2 × Fin 2)), inner_hermUnit_singletState,
    inner_singletState_sepBaseE2]; norm_num

/-- Strict inclusion $(V_{AB}^{\mathrm{frozen}})_+ \subsetneq (V_{AB}^{\mathcal{Q}})_+$, witnessed
by `tripletPlusState`. -/
theorem frozenTheory_stateCone_ssubset_hermPsdCone :
    (frozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
      (ProperCone.hermPsdCone (Fin 2 × Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) := by
  refine ⟨frozenTheory_stateCone_le_hermPsdCone, fun hsub => ?_⟩
  have hpsd : tripletPlusState ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) :=
    ProperCone.mem_hermPsdCone_iff.mpr (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf _)
  have heff : sepBaseE2 ∈ frozenTheory.effectCone := mem_frozenTheory_effectCone_iff.mpr
    ⟨sepBaseE2_mem_maxSepProperCone, by rw [inner_singletState_sepBaseE2]; norm_num⟩
  have hnn := frozenTheory.inner_nonneg (hsub hpsd) heff
  have hval : ⟪sepBaseE2, tripletPlusState⟫_ℝ = -1 / 2 := by
    rw [tripletPlusState, Matrix.HermFrobenius.inner_outerSelf_eq]
    simp [toMatrix_sepBaseE2, sepBaseE2Matrix_apply, tripletPlusVec, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- Strict state-cone hierarchy $(V_{AB}^{SEP})_+ \subsetneq (V_{AB}^{\mathrm{frozen}})_+
\subsetneq (V_{AB}^{\mathcal{Q}})_+$. -/
theorem frozenTheory_stateCone_strict_between :
    (sepProperCone (Fin 2) (Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
        (frozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ∧
      (frozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
        (ProperCone.hermPsdCone (Fin 2 × Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) :=
  ⟨sepProperCone_ssubset_frozenTheory_stateCone, frozenTheory_stateCone_ssubset_hermPsdCone⟩

/-! ### 3. Symmetric local-unitary invariance and distinguishability of $\Omega[5]$ -/

/-- Unitary conjugation identity for rank-one outer products. -/
theorem conj_vecMulVec {m : Type*} [Fintype m] (W : Matrix m m ℂ) (v : m → ℂ) :
    W * Matrix.vecMulVec v (star v) * Wᴴ = Matrix.vecMulVec (W *ᵥ v) (star (W *ᵥ v)) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma kronecker_self_mulVec_singletVec (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M ⊗ₖ M) *ᵥ singletVec = M.det • singletVec := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [singletVec, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- Symmetric local unitary invariance $(U \otimes U) \ket{\psi^-}\bra{\psi^-} (U \otimes U)^\dagger
= \ket{\psi^-}\bra{\psi^-}$. -/
theorem hermUnitaryConj_kronecker_self_singletState (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    hermUnitaryConj (kroneckerUnitary U U) singletState = singletState := by
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [toMatrix_hermUnitaryConj, toMatrix_singletState, conj_vecMulVec, coe_kroneckerUnitary,
    kronecker_self_mulVec_singletVec]
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det * star (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hUU, Matrix.det_one]
  ext p q; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, star_smul, smul_eq_mul]
  linear_combination (singletVec p * star (singletVec q)) * hdet

/-- For every $V \in U(2)$, $(V \otimes V) E_1 (V \otimes V)^\dagger$ is a valid effect of
`frozenTheory`. -/
theorem symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    frozenTheory.IsEffect (hermUnitaryConj (kroneckerUnitary V V) sepBaseE1) := by
  let W := kroneckerUnitary V V; rw [StateEffectSpace.isEffect_iff, frozenTheory_unit]
  have hsub : hermUnit (Fin 2 × Fin 2) - hermUnitaryConj W sepBaseE1 =
      hermUnitaryConj W sepBaseE2 := by
    rw [eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2]; apply Matrix.HermFrobenius.toMatrix_injective
    have hW1 := congrArg Matrix.HermFrobenius.toMatrix (hermUnitaryConj_unit W)
    simp only [toMatrix_hermUnitaryConj] at hW1
    simp only [map_sub, toMatrix_hermUnitaryConj, Matrix.sub_mul, Matrix.mul_sub, hW1]
  rw [hsub, mem_frozenTheory_effectCone_iff, mem_frozenTheory_effectCone_iff]
  have h1 : ⟪singletState, hermUnitaryConj W sepBaseE1⟫_ℝ = 1 / 2 := by
    conv_lhs => rw [← hermUnitaryConj_kronecker_self_singletState V]
    rw [inner_hermUnitaryConj, inner_singletState_sepBaseE1]
  have h2 : ⟪singletState, hermUnitaryConj W sepBaseE2⟫_ℝ = 1 / 2 := by
    conv_lhs => rw [← hermUnitaryConj_kronecker_self_singletState V]
    rw [inner_hermUnitaryConj, inner_singletState_sepBaseE2]
  exact ⟨⟨hermUnitaryConj_kronecker_mem_maxSepProperCone V V sepBaseE1_mem_maxSepProperCone,
    by linarith⟩, ⟨hermUnitaryConj_kronecker_mem_maxSepProperCone V V
    sepBaseE2_mem_maxSepProperCone, by linarith⟩⟩

/-- Both `sepBaseE1` and `sepBaseE2` remain valid effects in `frozenTheory`. -/
theorem sepBaseE1_E2_isEffect_frozenTheory :
    frozenTheory.IsEffect sepBaseE1 ∧ frozenTheory.IsEffect sepBaseE2 := by
  have h1 : frozenTheory.IsEffect sepBaseE1 := by
    simpa [kroneckerUnitary_one] using symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory 1
  exact ⟨h1, by rw [show sepBaseE2 = frozenTheory.unit - sepBaseE1 from
    frozenTheory_unit.symm ▸ eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2,
    StateEffectSpace.isEffect_unit_sub_iff]; exact h1⟩

/-- Every symmetric Table I measurement `table1Measurement V V` ($V \in U(2)$) remains a valid
binary measurement in `frozenTheory`. -/
theorem table1Measurement_symm_isMeasurement_frozenTheory (V : Matrix.unitaryGroup (Fin 2) ℂ) :
    frozenTheory.IsMeasurement (table1Measurement V V) := by
  refine frozenTheory.isMeasurement_of_mem_effectCone_sum_eq (fun k => ?_) ?_
  · rw [table1Measurement_apply]
    fin_cases k
    · dsimp
      rw [sepBaseMeasurement_zero]
      exact ((StateEffectSpace.isEffect_iff _ _).mp
        (symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory (star V))).1
    · dsimp
      rw [sepBaseMeasurement_one]
      have hsub : sepBaseE2 = hermUnit (Fin 2 × Fin 2) - sepBaseE1 :=
        eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2
      have hconj : hermUnitaryConj (kroneckerUnitary (star V) (star V)) sepBaseE2 =
          frozenTheory.unit - hermUnitaryConj (kroneckerUnitary (star V) (star V)) sepBaseE1 := by
        rw [hsub, frozenTheory_unit]
        apply Matrix.HermFrobenius.toMatrix_injective
        have hW1 := congrArg Matrix.HermFrobenius.toMatrix
          (hermUnitaryConj_unit (kroneckerUnitary (star V) (star V)))
        simp only [toMatrix_hermUnitaryConj, map_sub] at hW1 ⊢
        simp only [Matrix.mul_sub, Matrix.sub_mul, hW1]
      rw [hconj]
      exact ((StateEffectSpace.isEffect_iff _ _).mp
        ((StateEffectSpace.isEffect_unit_sub_iff _ _).mpr
          (symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory (star V)))).1
  · have hm := ((sepTheory (Fin 2) (Fin 2)).isMeasurement_iff (table1Measurement V V)).mp
      (table1Measurement_isMeasurement V V)
    simpa [frozenTheory_unit, sepTheory_unit] using hm.2

/-- The base Table I measurement `table1Measurement 1 1` (`{E_1, E_2}`) remains a valid binary
measurement in `frozenTheory`. -/
theorem table1Measurement_id_isMeasurement_frozenTheory :
    frozenTheory.IsMeasurement (table1Measurement 1 1) :=
  table1Measurement_symm_isMeasurement_frozenTheory 1

/-- Asymmetric Table I measurements such as `table1Measurement 1 unitaryB1x` (whose second outcome
equals `frozenDiscardedEffect`) are not valid measurements in `frozenTheory`. -/
theorem not_table1Measurement_B1x_isMeasurement_frozenTheory :
    ¬ frozenTheory.IsMeasurement (table1Measurement 1 unitaryB1x) := by
  intro hm
  have heff : frozenTheory.IsEffect (table1Measurement 1 unitaryB1x 1) :=
    ((StateEffectSpace.isMeasurement_iff _ _).mp hm).1 1
  have hEq : table1Measurement 1 unitaryB1x 1 = frozenDiscardedEffect := by
    simp [table1Measurement_apply, sepBaseMeasurement_one, frozenDiscardedEffect, star_unitaryB1x]
  exact frozenDiscardedEffect_discarded_in_frozenTheory.2 (hEq ▸ heff)

/-- Orthogonal Pauli eigenprojectors along the same axis sum to `hermUnit (Fin 2)`. -/
theorem pauliSingleState_add_not (κ : PauliAxis) (s : Bool) :
    pauliSingleState κ s + pauliSingleState κ (!s) = hermUnit (Fin 2) := by
  apply Matrix.HermFrobenius.toMatrix_injective; ext i j; cases κ <;> cases s <;>
    fin_cases i <;> fin_cases j <;> simp [pauliSingleState_def, blochState_def,
    blochMatrix_apply] <;> norm_num

private lemma localPauliEffect_distinguishes_same_axis (κ : PauliAxis) :
    let E := hermKronecker (pauliSingleState κ true) (hermUnit (Fin 2))
    frozenTheory.IsEffect E ∧
      ⟪E, omega12State (κ, true, true)⟫_ℝ = 1 ∧ ⟪E, omega12State (κ, false, false)⟫_ℝ = 0 := by
  intro E
  have hpsd1 := hermKronecker_mem_hermPsdCone (pauliSingleState_mem_hermPsdCone κ true)
    (hermUnit_mem_hermPsdCone (Fin 2))
  have hadd : E + hermKronecker (pauliSingleState κ false) (hermUnit (Fin 2)) =
      hermUnit (Fin 2 × Fin 2) := by
    dsimp [E]; rw [← hermKronecker_add_left]
    simpa [hermKronecker_unit] using
      congrArg (fun A => hermKronecker A (hermUnit (Fin 2))) (pauliSingleState_add_not κ true)
  have hpsd2 : hermUnit (Fin 2 × Fin 2) - E ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) := by
    rw [(eq_sub_of_add_eq' hadd).symm]
    exact hermKronecker_mem_hermPsdCone (pauliSingleState_mem_hermPsdCone κ false)
      (hermUnit_mem_hermPsdCone (Fin 2))
  refine ⟨by rw [StateEffectSpace.isEffect_iff, frozenTheory_unit, mem_frozenTheory_effectCone_iff,
      mem_frozenTheory_effectCone_iff]; exact
    ⟨⟨hermPsdCone_le_maxSepProperCone _ _ hpsd1,
        ProperCone.inner_nonneg_of_mem_hermPsdCone singletState_mem_hermPsdCone hpsd1⟩,
      ⟨hermPsdCone_le_maxSepProperCone _ _ hpsd2,
        ProperCone.inner_nonneg_of_mem_hermPsdCone singletState_mem_hermPsdCone hpsd2⟩⟩, ?_, ?_⟩ <;>
  · rw [omega12State_def]; dsimp only [E]; rw [inner_hermKronecker]; simp_rw [pauliSingleState_def]
    rw [inner_hermUnit_hermBlochState, mul_one, Matrix.HermFrobenius.inner_eq_re_trace_mul]
    simp_rw [toMatrix_hermBlochState]; rw [re_trace_blochState_mul]
    cases κ <;> simp [dotProduct, Fin.sum_univ_three]

private lemma symmUnitary_distinguishes_cross (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {idx₁ idx₂ : Omega12Idx}
    (h1 : hermUnitaryConj U (pauliSingleState idx₁.1 idx₁.2.1) = pauliSingleState .x true)
    (h1' : hermUnitaryConj U (pauliSingleState idx₁.1 idx₁.2.2) = pauliSingleState .x true)
    (h2 : hermUnitaryConj U (pauliSingleState idx₂.1 idx₂.2.1) = pauliSingleState .z true)
    (h2' : hermUnitaryConj U (pauliSingleState idx₂.1 idx₂.2.2) = pauliSingleState .z true) :
    ∃ E, frozenTheory.IsEffect E ∧ ⟪E, omega12State idx₁⟫_ℝ = 1 ∧ ⟪E, omega12State idx₂⟫_ℝ = 0 := by
  have hU : U * star U = 1 := Subtype.ext (Matrix.mem_unitaryGroup_iff.mp U.2)
  have hmul : kroneckerUnitary U U * kroneckerUnitary (star U) (star U) = 1 := by
    rw [kroneckerUnitary_mul, hU, kroneckerUnitary_one]
  refine ⟨hermUnitaryConj (kroneckerUnitary (star U) (star U)) sepBaseE1,
    symmetricUnitaryConj_sepBaseE1_isEffect_frozenTheory (star U), ?_, ?_⟩
  · rw [← inner_hermUnitaryConj (kroneckerUnitary U U), ← hermUnitaryConj_mul_eq, hmul,
      hermUnitaryConj_one_eq, omega12State_def, hermUnitaryConj_kronecker_eq, h1, h1',
      ← omega12State_def (.x, true, true)]; exact sepBaseE1_E2_omega_xx_zz.1
  · rw [← inner_hermUnitaryConj (kroneckerUnitary U U), ← hermUnitaryConj_mul_eq, hmul,
      hermUnitaryConj_one_eq, omega12State_def, hermUnitaryConj_kronecker_eq, h2, h2',
      ← omega12State_def (.z, true, true)]; exact sepBaseE1_E2_omega_xx_zz.2.1

/-- Index map for $\Omega[5] = \{\omega_{xx}, \omega_{yy}, \omega_{\bar{y}\bar{y}}, \omega_{zz},
\omega_{\bar{z}\bar{z}}\}$. -/
def omega5Idx : Fin 5 → Omega12Idx
  | 0 => (.x, true, true) | 1 => (.y, true, true) | 2 => (.y, false, false)
  | 3 => (.z, true, true) | 4 => (.z, false, false)

/-- Evaluation of `omega5Idx` at index `3`. -/
@[simp] theorem omega5Idx_three : omega5Idx 3 = (.z, true, true) := by rfl

/-- Evaluation of `omega5Idx` at index `4`. -/
@[simp] theorem omega5Idx_four : omega5Idx 4 = (.z, false, false) := by rfl

/-- Enumeration of $\Omega[5]$ in `Matrix.HermFrobenius (Fin 2 × Fin 2)`. -/
def omega5State (k : Fin 5) : Matrix.HermFrobenius (Fin 2 × Fin 2) := omega12State (omega5Idx k)

/-- Pointwise evaluation of `omega5State`. -/
@[simp] theorem omega5State_apply (k : Fin 5) : omega5State k = omega12State (omega5Idx k) := by rfl

/-- Every state in `omega5State` is normalized in `frozenTheory`. -/
theorem omega5State_isNormalizedState_frozenTheory (k : Fin 5) :
    frozenTheory.IsNormalizedState (omega5State k) := by
  have hsep := (StateEffectSpace.isNormalizedState_iff _ _).mp
    (omega12State_isNormalizedState (omega5Idx k))
  rw [sepTheory_stateCone, sepTheory_unit] at hsep; exact (StateEffectSpace.isNormalizedState_iff
    _ _).mpr ⟨sepProperCone_le_frozenTheory_stateCone hsep.1, frozenTheory_unit.symm ▸ hsep.2⟩

private lemma exists_effect_omega5_of_lt {i j : Fin 5} (hij : i < j) :
    ∃ E, frozenTheory.IsEffect E ∧ ⟪E, omega5State i⟫_ℝ = 1 ∧ ⟪E, omega5State j⟫_ℝ = 0 := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    try omega
  all_goals dsimp only [omega5State, omega5Idx]
  · exact symmUnitary_distinguishes_cross unitaryA0y (by simp) (by simp) (by simp) (by simp)
  · exact symmUnitary_distinguishes_cross unitaryA1y (by simp) (by simp) (by simp) (by simp)
  · exact symmUnitary_distinguishes_cross 1 (by simp) (by simp) (by simp) (by simp)
  · apply symmUnitary_distinguishes_cross (unitaryB1x * unitaryA1z) <;> simp
  · obtain ⟨hE, h1, h0⟩ := localPauliEffect_distinguishes_same_axis .y; exact ⟨_, hE, h1, h0⟩
  · exact symmUnitary_distinguishes_cross unitaryB0y (by simp) (by simp) (by simp) (by simp)
  · apply symmUnitary_distinguishes_cross (unitaryB0y * unitaryA1z) <;> simp
  · exact symmUnitary_distinguishes_cross unitaryB1y (by simp) (by simp) (by simp) (by simp)
  · apply symmUnitary_distinguishes_cross (unitaryB1y * unitaryA1z) <;> simp
  · obtain ⟨hE, h1, h0⟩ := localPauliEffect_distinguishes_same_axis .z; exact ⟨_, hE, h1, h0⟩

/-- The 5-state product ensemble `omega5State` ($\Omega[5]$) is perfectly pairwise distinguishable
in `frozenTheory`. -/
theorem omega5State_isPairwiseDistinguishable :
    frozenTheory.IsPairwiseDistinguishable omega5State := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff]
  refine ⟨omega5State_isNormalizedState_frozenTheory, fun i j hij => ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact exists_effect_omega5_of_lt hlt
  · exact False.elim (hij rfl)
  · obtain ⟨E, hE, h1, h0⟩ := exists_effect_omega5_of_lt hgt
    have hn : ∀ k, ⟪frozenTheory.unit, omega5State k⟫_ℝ = 1 := fun k =>
      ((StateEffectSpace.isNormalizedState_iff _ _).mp
        (omega5State_isNormalizedState_frozenTheory k)).2
    exact ⟨frozenTheory.unit - E, (frozenTheory.isEffect_unit_sub_iff E).mpr hE,
      by rw [inner_sub_left, hn i, h0, sub_zero], by rw [inner_sub_left, hn j, h1, sub_self]⟩

/-- `frozenTheory` wins $\mathcal{P}_D^{[5]}$ perfectly. -/
theorem frozenTheory_canWin_five : CanWinPairwiseGameN frozenTheory 5 :=
  (prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable frozenTheory 5).mpr ⟨omega5State,
    omega5State_isPairwiseDistinguishable⟩

/-- `frozenTheory` yields stronger-than-quantum time-like correlations in $\mathcal{P}_D^{[5]}$. -/
theorem frozenTheory_stronger_timelike_than_two_qubits :
    CanWinPairwiseGameN frozenTheory 5 ∧ ¬ CanWinPairwiseGameN (nQubitQuantumTheory 2) 5 :=
  ⟨frozenTheory_canWin_five, prop2_quantum_cannot_win_gt_two_pow (by norm_num)⟩

/-! ### 4. Space-like CHSH Bell nonlocality of `singletState` in `frozenTheory` -/

/-- Opposite Bloch projectors `hermBlochState v` and `hermBlochState (-v)` sum to
`hermUnit (Fin 2)`. -/
theorem hermBlochState_add_neg (v : Fin 3 → ℝ) :
    hermBlochState v + hermBlochState (-v) = hermUnit (Fin 2) := by
  apply Matrix.HermFrobenius.toMatrix_injective; ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [blochState_def, blochMatrix_apply] <;> ring

/-- Bundled Hermitian Pauli observable $\vec{v} \cdot \vec{\sigma}$ on a single qubit. -/
def hermPauli (v : Fin 3 → ℝ) : Matrix.HermFrobenius (Fin 2) :=
  hermBlochState v - hermBlochState (-v)

/-- Definitional unfolding of `hermPauli`. -/
theorem hermPauli_def (v : Fin 3 → ℝ) :
    hermPauli v = hermBlochState v - hermBlochState (-v) := by rfl

/-- Underlying matrix of `hermPauli v` is `TauCeti.pauli v`. -/
@[simp] theorem toMatrix_hermPauli (v : Fin 3 → ℝ) : (hermPauli v).toMatrix = TauCeti.pauli v := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermPauli, blochState_def, blochMatrix_apply, TauCeti.pauli_apply] <;> ring

/-- Expectation of `hermPauli v` on any PSD single-qubit operator is bounded by its trace when
`v ⬝ᵥ v ≤ 1`. -/
theorem abs_inner_hermPauli_le_inner_hermUnit {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v ≤ 1)
    {A : Matrix.HermFrobenius (Fin 2)} (hA : A ∈ ProperCone.hermPsdCone (Fin 2)) :
    |⟪hermPauli v, A⟫_ℝ| ≤ ⟪hermUnit (Fin 2), A⟫_ℝ := by
  obtain ⟨a₀, nA, hEqA⟩ := exists_blochMatrix_of_isHermitian A.isHermitian_toMatrix
  have hA_eq : A = Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ nA)
      (isHermitian_blochMatrix a₀ nA) := Matrix.HermFrobenius.toMatrix_injective hEqA.symm
  subst hA_eq; rw [ProperCone.mem_hermPsdCone_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    posSemidef_blochMatrix_iff] at hA
  have htr : ⟪hermUnit (Fin 2), Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ nA)
      (isHermitian_blochMatrix a₀ nA)⟫_ℝ = 2 * a₀ := by
    rw [inner_hermUnit_left, Matrix.HermFrobenius.toMatrix_ofIsHermitian, trace_blochMatrix]
    norm_num
  have hpauli : ⟪hermPauli v, Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ nA)
      (isHermitian_blochMatrix a₀ nA)⟫_ℝ = 2 * (v ⬝ᵥ nA) := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermPauli, show TauCeti.pauli v =
        blochMatrix 0 v by rw [blochMatrix_def, Complex.ofReal_zero, zero_smul, zero_add],
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, re_trace_blochMatrix_mul_blochMatrix]; ring
  rw [htr, hpauli, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hid : (v ⬝ᵥ v) * (nA ⬝ᵥ nA) - (v ⬝ᵥ nA) ^ 2 = (v 0 * nA 1 - v 1 * nA 0) ^ 2 +
      (v 0 * nA 2 - v 2 * nA 0) ^ 2 + (v 1 * nA 2 - v 2 * nA 1) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  have hlag : (v ⬝ᵥ nA) ^ 2 ≤ (v ⬝ᵥ v) * (nA ⬝ᵥ nA) := by
    linarith [show 0 ≤ (v ⬝ᵥ v) * (nA ⬝ᵥ nA) - (v ⬝ᵥ nA) ^ 2 by rw [hid]; positivity]
  have hnA_nn : 0 ≤ nA ⬝ᵥ nA := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (nA 0), sq_nonneg (nA 1), sq_nonneg (nA 2)]
  linarith [abs_le.mpr (abs_le_of_sq_le_sq'
    (hlag.trans ((mul_le_mul hv hA.2 hnA_nn zero_le_one).trans_eq (one_mul _))) hA.1)]

/-- Binary projective Pauli measurement $\{ \frac{1}{2}(I + \vec{v}\cdot\vec{\sigma}),
\frac{1}{2}(I - \vec{v}\cdot\vec{\sigma}) \}$ along Bloch direction `v`. -/
def blochBinaryMeas (v : Fin 3 → ℝ) : Fin 2 → Matrix.HermFrobenius (Fin 2) :=
  ![hermBlochState v, hermBlochState (-v)]

/-- Definitional unfolding of `blochBinaryMeas`. -/
theorem blochBinaryMeas_def (v : Fin 3 → ℝ) :
    blochBinaryMeas v = ![hermBlochState v, hermBlochState (-v)] := by rfl

/-- Outcome `0` (`+1`) of `blochBinaryMeas v`. -/
@[simp] theorem blochBinaryMeas_zero (v : Fin 3 → ℝ) : blochBinaryMeas v 0 = hermBlochState v := by
  rfl

/-- Outcome `1` (`-1`) of `blochBinaryMeas v`. -/
@[simp] theorem blochBinaryMeas_one (v : Fin 3 → ℝ) :
    blochBinaryMeas v 1 = hermBlochState (-v) := by rfl

/-- `blochBinaryMeas v` is a valid quantum measurement whenever `v ⬝ᵥ v ≤ 1`. -/
theorem blochBinaryMeas_isMeasurement {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    (quantumTheory (Fin 2)).IsMeasurement (blochBinaryMeas v) := by
  refine StateEffectSpace.isMeasurement_of_mem_effectCone_sum_eq _ (fun i => ?_) ?_
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, blochBinaryMeas_zero, blochBinaryMeas_one,
      mem_quantumTheory_effectCone_iff, ← ProperCone.mem_hermPsdCone_iff,
      hermBlochState_mem_hermPsdCone_iff]
    · exact hv
    · simpa [dotProduct] using hv
  · rw [Fin.sum_univ_two, blochBinaryMeas_zero, blochBinaryMeas_one, hermBlochState_add_neg,
      quantumTheory_unit]

/-- Every positive semidefinite two-qubit operator lies in `frozenTheory.effectCone`. -/
theorem hermPsdCone_le_frozenTheory_effectCone {E : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hE : E ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2)) : E ∈ frozenTheory.effectCone :=
  mem_frozenTheory_effectCone_iff.mpr ⟨hermPsdCone_le_maxSepProperCone _ _ hE,
    ProperCone.inner_nonneg_of_mem_hermPsdCone singletState_mem_hermPsdCone hE⟩

/-- Every product of two single-qubit quantum effects is a valid effect in `frozenTheory`. -/
theorem hermKronecker_isEffect_frozenTheory {EA EB : Matrix.HermFrobenius (Fin 2)}
    (hA : (quantumTheory (Fin 2)).IsEffect EA) (hB : (quantumTheory (Fin 2)).IsEffect EB) :
    frozenTheory.IsEffect (hermKronecker EA EB) := by
  rw [StateEffectSpace.isEffect_iff, quantumTheory_unit] at hA hB
  simp only [mem_quantumTheory_effectCone_iff, ← ProperCone.mem_hermPsdCone_iff] at hA hB
  have hsub : hermUnit (Fin 2 × Fin 2) - hermKronecker EA EB =
      hermKronecker (hermUnit (Fin 2) - EA) (hermUnit (Fin 2)) +
        hermKronecker EA (hermUnit (Fin 2) - EB) := by
    apply Matrix.HermFrobenius.toMatrix_injective; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [map_sub, map_add, toMatrix_hermUnit, toMatrix_hermKronecker, Matrix.sub_apply,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2] <;> ring
  rw [StateEffectSpace.isEffect_iff, frozenTheory_unit, hsub]
  exact ⟨hermPsdCone_le_frozenTheory_effectCone (hermKronecker_mem_hermPsdCone hA.1 hB.1),
    hermPsdCone_le_frozenTheory_effectCone ((ProperCone.hermPsdCone _).add_mem
      (hermKronecker_mem_hermPsdCone hA.2 (hermUnit_mem_hermPsdCone (Fin 2)))
      (hermKronecker_mem_hermPsdCone hA.1 hB.2))⟩

private lemma kronecker_isMeasurement_of_psd_le {m n κ₁ κ₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ₁] [Fintype κ₂]
    (S : StateEffectSpace (Matrix.HermFrobenius (m × n))) (hunit : S.unit = hermUnit (m × n))
    (hcone : ∀ {E}, E ∈ ProperCone.hermPsdCone (m × n) → E ∈ S.effectCone)
    {MA : κ₁ → Matrix.HermFrobenius m} {MB : κ₂ → Matrix.HermFrobenius n}
    (hA : (quantumTheory m).IsMeasurement MA) (hB : (quantumTheory n).IsMeasurement MB) :
    S.IsMeasurement (fun p : κ₁ × κ₂ => hermKronecker (MA p.1) (MB p.2)) := by
  rw [StateEffectSpace.isMeasurement_iff] at hA hB
  refine StateEffectSpace.isMeasurement_of_mem_effectCone_sum_eq S (fun p => hcone ?_) ?_
  · exact hermKronecker_mem_hermPsdCone
      (ProperCone.mem_hermPsdCone_iff.mpr (mem_quantumTheory_effectCone_iff.mp
        ((StateEffectSpace.isEffect_iff _ _).mp (hA.1 p.1)).1))
      (ProperCone.mem_hermPsdCone_iff.mpr (mem_quantumTheory_effectCone_iff.mp
        ((StateEffectSpace.isEffect_iff _ _).mp (hB.1 p.2)).1))
  · rw [Fintype.sum_prod_type]
    have hsum : (∑ a : κ₁, ∑ b : κ₂, hermKronecker (MA a) (MB b)) =
        hermKronecker (∑ a : κ₁, MA a) (∑ b : κ₂, MB b) := by
      apply Matrix.HermFrobenius.toMatrix_injective; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [map_sum, toMatrix_hermKronecker, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum, hA.2, hB.2, quantumTheory_unit, quantumTheory_unit, hermKronecker_unit, hunit]

/-- Product of two local quantum measurements is a valid joint measurement in `quantumTheory`. -/
theorem kronecker_isMeasurement_quantumTheory {m n κ₁ κ₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ₁] [Fintype κ₂]
    {MA : κ₁ → Matrix.HermFrobenius m} {MB : κ₂ → Matrix.HermFrobenius n}
    (hA : (quantumTheory m).IsMeasurement MA) (hB : (quantumTheory n).IsMeasurement MB) :
    (quantumTheory (m × n)).IsMeasurement (fun p : κ₁ × κ₂ => hermKronecker (MA p.1) (MB p.2)) :=
  kronecker_isMeasurement_of_psd_le _ (quantumTheory_unit _)
    (fun h => mem_quantumTheory_effectCone_iff.mpr (ProperCone.mem_hermPsdCone_iff.mp h)) hA hB

/-- Product of two local quantum measurements is a valid joint measurement in `sepTheory`. -/
theorem kronecker_isMeasurement_sepTheory {m n κ₁ κ₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ₁] [Fintype κ₂]
    {MA : κ₁ → Matrix.HermFrobenius m} {MB : κ₂ → Matrix.HermFrobenius n}
    (hA : (quantumTheory m).IsMeasurement MA) (hB : (quantumTheory n).IsMeasurement MB) :
    (sepTheory m n).IsMeasurement (fun p : κ₁ × κ₂ => hermKronecker (MA p.1) (MB p.2)) :=
  kronecker_isMeasurement_of_psd_le _ (sepTheory_unit _ _)
    (fun h => (mem_sepTheory_effectCone_iff).mpr (hermPsdCone_le_maxSepProperCone _ _ h)) hA hB

/-- Product of two single-qubit quantum measurements is a valid joint measurement in
`frozenTheory`. -/
theorem kronecker_isMeasurement_frozenTheory {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {MA : κ₁ → Matrix.HermFrobenius (Fin 2)} {MB : κ₂ → Matrix.HermFrobenius (Fin 2)}
    (hA : (quantumTheory (Fin 2)).IsMeasurement MA)
    (hB : (quantumTheory (Fin 2)).IsMeasurement MB) :
    frozenTheory.IsMeasurement (fun p : κ₁ × κ₂ => hermKronecker (MA p.1) (MB p.2)) :=
  kronecker_isMeasurement_of_psd_le _ frozenTheory_unit
    (fun h => hermPsdCone_le_frozenTheory_effectCone h) hA hB

/-- Expectation correlator $\sum_{a,b} (-1)^{a+b} \langle M^A_u(a) \otimes M^B_v(b), \rho \rangle$
of local binary Bloch measurements on state `ρ`. -/
def chshCorrelator (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ p : Fin 2 × Fin 2, ((-1 : ℝ) ^ (p.1.1 + p.2.1)) *
    ⟪hermKronecker (blochBinaryMeas u p.1) (blochBinaryMeas v p.2), ρ⟫_ℝ

/-- Definitional unfolding of `chshCorrelator`. -/
theorem chshCorrelator_def (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)) (u v : Fin 3 → ℝ) :
    chshCorrelator ρ u v = ∑ p : Fin 2 × Fin 2, ((-1 : ℝ) ^ (p.1.1 + p.2.1)) *
      ⟪hermKronecker (blochBinaryMeas u p.1) (blochBinaryMeas v p.2), ρ⟫_ℝ := by rfl

/-- `chshCorrelator ρ u v` equals `⟪hermKronecker (hermPauli u) (hermPauli v), ρ⟫_ℝ`. -/
theorem chshCorrelator_eq_inner_hermPauli (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2))
    (u v : Fin 3 → ℝ) :
    chshCorrelator ρ u v = ⟪hermKronecker (hermPauli u) (hermPauli v), ρ⟫_ℝ := by
  rw [chshCorrelator_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.add_zero, pow_zero,
    pow_one, one_mul, neg_one_mul, blochBinaryMeas_zero, blochBinaryMeas_one]
  rw [show (1 + 1 : ℕ) = 2 from rfl, neg_one_sq, one_mul, hermPauli_def, hermPauli_def]
  simp only [sub_eq_add_neg, ← neg_one_smul ℝ (hermBlochState _), hermKronecker_add_left,
    hermKronecker_add_right, hermKronecker_smul_left, hermKronecker_smul_right, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial]; ring

/-- CHSH Bell expression $E(u_0, v_0) + E(u_0, v_1) + E(u_1, v_0) - E(u_1, v_1)$ evaluated from
local binary measurement probabilities on state `ρ`. -/
def chshValue (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)) (u0 u1 v0 v1 : Fin 3 → ℝ) : ℝ :=
  chshCorrelator ρ u0 v0 + chshCorrelator ρ u0 v1 + chshCorrelator ρ u1 v0 - chshCorrelator ρ u1 v1

/-- Definitional unfolding of `chshValue`. -/
theorem chshValue_def (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)) (u0 u1 v0 v1 : Fin 3 → ℝ) :
    chshValue ρ u0 u1 v0 v1 = chshCorrelator ρ u0 v0 + chshCorrelator ρ u0 v1 +
      chshCorrelator ρ u1 v0 - chshCorrelator ρ u1 v1 := by rfl

private lemma abs_chsh_four_real {a0 a1 b0 b1 ta tb : ℝ}
    (ha0 : |a0| ≤ ta) (ha1 : |a1| ≤ ta) (hb0 : |b0| ≤ tb) (hb1 : |b1| ≤ tb) :
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 * (ta * tb) := by
  have hta : 0 ≤ ta := (abs_nonneg a0).trans ha0
  rw [show a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) by ring]
  have htri : |a0 * (b0 + b1) + a1 * (b0 - b1)| ≤ |a0| * |b0 + b1| + |a1| * |b0 - b1| := by
    simpa [abs_mul] using abs_add_le (a0 * (b0 + b1)) (a1 * (b0 - b1))
  have h1 := mul_le_mul_of_nonneg_right ha0 (abs_nonneg (b0 + b1))
  have h2 := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (b0 - b1))
  have h3 : |b0 + b1| + |b0 - b1| ≤ 2 * tb := by
    rw [abs_le] at hb0 hb1
    rcases le_or_gt (b0 + b1) 0 with hp | hp <;> rcases le_or_gt (b0 - b1) 0 with hm | hm <;>
      [rw [abs_of_nonpos hp, abs_of_nonpos hm]; rw [abs_of_nonpos hp, abs_of_pos hm];
       rw [abs_of_pos hp, abs_of_nonpos hm]; rw [abs_of_pos hp, abs_of_pos hm]] <;> linarith
  nlinarith

/-- Every normalized separable state `ρ ∈ (sepTheory (Fin 2) (Fin 2)).normalizedStates` satisfies
the Bell–CHSH local bound `|chshValue ρ u0 u1 v0 v1| ≤ 2`. -/
theorem abs_chshValue_le_two_of_mem_sepTheory {ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hρ : ρ ∈ (sepTheory (Fin 2) (Fin 2)).normalizedStates) {u0 u1 v0 v1 : Fin 3 → ℝ}
    (hu0 : u0 ⬝ᵥ u0 ≤ 1) (hu1 : u1 ⬝ᵥ u1 ≤ 1) (hv0 : v0 ⬝ᵥ v0 ≤ 1) (hv1 : v1 ⬝ᵥ v1 ≤ 1) :
    |chshValue ρ u0 u1 v0 v1| ≤ 2 := by
  let W := hermKronecker (hermPauli u0) (hermPauli v0) + hermKronecker (hermPauli u0)
    (hermPauli v1) + hermKronecker (hermPauli u1) (hermPauli v0) -
    hermKronecker (hermPauli u1) (hermPauli v1)
  have hW_eq : ∀ Z, chshValue Z u0 u1 v0 v1 = ⟪W, Z⟫_ℝ := fun Z => by
    rw [chshValue_def, inner_sub_left, inner_add_left, inner_add_left]
    simp only [chshCorrelator_eq_inner_hermPauli]
  let K : ConvexCone ℝ (Matrix.HermFrobenius (Fin 2 × Fin 2)) := {
    carrier := {Z | |⟪W, Z⟫_ℝ| ≤ 2 * ⟪hermUnit (Fin 2 × Fin 2), Z⟫_ℝ}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      rw [inner_smul_right, inner_smul_right, abs_mul, abs_of_pos hc]; nlinarith
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      rw [inner_add_right, inner_add_right]; exact (abs_add_le _ _).trans (by linarith) }
  have hK : ∀ Z ∈ sepConvexCone (Fin 2) (Fin 2), Z ∈ K := fun Z hZ => by
    refine ConvexCone.hull_min ?_ (sepConvexCone_def (Fin 2) (Fin 2) ▸ hZ)
    rintro _ ⟨A, hA, B, hB, rfl⟩
    change |⟪W, hermKronecker A B⟫_ℝ| ≤ 2 * ⟪hermUnit (Fin 2 × Fin 2), hermKronecker A B⟫_ℝ
    simp only [W, inner_sub_left, inner_add_left, inner_hermKronecker]
    rw [← hermKronecker_unit, inner_hermKronecker]
    exact abs_chsh_four_real (abs_inner_hermPauli_le_inner_hermUnit hu0 hA)
      (abs_inner_hermPauli_le_inner_hermUnit hu1 hA) (abs_inner_hermPauli_le_inner_hermUnit hv0 hB)
      (abs_inner_hermPauli_le_inner_hermUnit hv1 hB)
  rw [StateEffectSpace.mem_normalizedStates, StateEffectSpace.isNormalizedState_iff,
    sepTheory_stateCone, sepTheory_unit] at hρ
  change ρ ∈ sepProperCone (Fin 2) (Fin 2) ∧ _ at hρ; rw [mem_sepProperCone_iff] at hρ
  simpa [K, hρ.2, hW_eq] using hK ρ hρ.1

/-- Exact isotropic singlet correlator `chshCorrelator singletState u v = -(u ⬝ᵥ v)`. -/
theorem chshCorrelator_singletState (u v : Fin 3 → ℝ) :
    chshCorrelator singletState u v = -(u ⬝ᵥ v) := by
  rw [chshCorrelator_eq_inner_hermPauli, inner_singletState_right]
  simp [toMatrix_hermKronecker, toMatrix_hermPauli, TauCeti.pauli_apply, singletVec, dotProduct,
    Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Exact Tsirelson CHSH violation `chshValue singletState u0 u1 v0 v1 = 2 * Real.sqrt 2 > 2` on
`singletState` for explicit single-qubit Bloch directions. -/
theorem chshValue_singletState_tsirelson :
    let u0 : Fin 3 → ℝ := ![0, 0, 1]; let u1 : Fin 3 → ℝ := ![1, 0, 0]
    let v0 : Fin 3 → ℝ := ![-(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
    let v1 : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
    u0 ⬝ᵥ u0 = 1 ∧ u1 ⬝ᵥ u1 = 1 ∧ v0 ⬝ᵥ v0 = 1 ∧ v1 ⬝ᵥ v1 = 1 ∧
      chshValue singletState u0 u1 v0 v1 = 2 * Real.sqrt 2 ∧ (2 : ℝ) < 2 * Real.sqrt 2 := by
  intro u0 u1 v0 v1; have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : u0 ⬝ᵥ u0 = 1 ∧ u1 ⬝ᵥ u1 = 1 ∧ v0 ⬝ᵥ v0 = 1 ∧ v1 ⬝ᵥ v1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [u0, u1, v0, v1, dotProduct, Fin.sum_univ_three] <;>
      · ring_nf; rw [inv_pow, hsq2]; norm_num
  have hchsh : chshValue singletState u0 u1 v0 v1 = 2 * Real.sqrt 2 := by
    rw [chshValue_def, chshCorrelator_singletState, chshCorrelator_singletState,
      chshCorrelator_singletState, chshCorrelator_singletState]
    simp only [u0, u1, v0, v1, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_neg, zero_mul, add_zero, zero_add,
      neg_neg, sub_neg_eq_add]
    have h4 : (4 : ℝ) * (Real.sqrt 2)⁻¹ = 2 * Real.sqrt 2 := by
      field_simp [show Real.sqrt 2 ≠ 0 by positivity]; linarith [hsq2]
    linarith [h4]
  exact ⟨hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hchsh,
    by linarith [Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)]⟩

/-- `frozenTheory` exhibits space-like Bell–CHSH nonlocality: `singletState` is an allowed
normalized state and local product Bloch measurements (valid in `frozenTheory`) achieve CHSH value
strictly greater than the separable local bound `2`. -/
theorem frozenTheory_allows_chsh_nonlocality :
    ∃ (ρ : Matrix.HermFrobenius (Fin 2 × Fin 2)) (u0 u1 v0 v1 : Fin 3 → ℝ),
      frozenTheory.IsNormalizedState ρ ∧
      u0 ⬝ᵥ u0 ≤ 1 ∧ u1 ⬝ᵥ u1 ≤ 1 ∧ v0 ⬝ᵥ v0 ≤ 1 ∧ v1 ⬝ᵥ v1 ≤ 1 ∧
      (∀ x y : Fin 2, frozenTheory.IsMeasurement (fun p : Fin 2 × Fin 2 =>
        hermKronecker (blochBinaryMeas (if x = 0 then u0 else u1) p.1)
          (blochBinaryMeas (if y = 0 then v0 else v1) p.2))) ∧
      2 < chshValue ρ u0 u1 v0 v1 ∧
      ∀ σ ∈ (sepTheory (Fin 2) (Fin 2)).normalizedStates, |chshValue σ u0 u1 v0 v1| ≤ 2 := by
  let u0 : Fin 3 → ℝ := ![0, 0, 1]; let u1 : Fin 3 → ℝ := ![1, 0, 0]
  let v0 : Fin 3 → ℝ := ![-(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
  let v1 : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
  obtain ⟨hu0, hu1, hv0, hv1, hchsh, hlt⟩ := chshValue_singletState_tsirelson
  exact ⟨singletState, u0, u1, v0, v1, singletState_isNormalizedState_frozenTheory, hu0.le,
    hu1.le, hv0.le, hv1.le, fun x y => kronecker_isMeasurement_frozenTheory
      (blochBinaryMeas_isMeasurement (by fin_cases x <;> [exact hu0.le; exact hu1.le]))
      (blochBinaryMeas_isMeasurement (by fin_cases y <;> [exact hv0.le; exact hv1.le])),
    hchsh.symm ▸ hlt, fun σ hσ =>
      abs_chshValue_le_two_of_mem_sepTheory hσ hu0.le hu1.le hv0.le hv1.le⟩

/-! ### 5. Dual intermediate composition $\overline{SEP} - \xi_{NP}$ (Fig. 1(c)) -/

/-- Dual intermediate bipartite composition $\overline{SEP} - \xi_{NP}$, adjoining
`singletState` to the effect cone and restricting states to
`intermediateMaxSepCone (Fin 2) (Fin 2) {singletState}`. -/
def dualFrozenTheory : StateEffectSpace (Matrix.HermFrobenius (Fin 2 × Fin 2)) :=
  intermediateMaxSepTheory (Fin 2) (Fin 2) {singletState}

/-- State cone of `dualFrozenTheory`. -/
@[simp] theorem dualFrozenTheory_stateCone :
    dualFrozenTheory.stateCone = intermediateMaxSepCone (Fin 2) (Fin 2) {singletState} := by
  rw [dualFrozenTheory, intermediateMaxSepTheory_stateCone]

/-- Unit effect of `dualFrozenTheory` is `hermUnit (Fin 2 × Fin 2)`. -/
@[simp] theorem dualFrozenTheory_unit : dualFrozenTheory.unit = hermUnit (Fin 2 × Fin 2) := by
  rw [dualFrozenTheory, intermediateMaxSepTheory_unit]

private lemma sepBaseE1_not_mem_hermPsdCone :
    sepBaseE1 ∉ ProperCone.hermPsdCone (Fin 2 × Fin 2) := by
  rw [ProperCone.mem_hermPsdCone_iff]
  intro hpsd
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hv_nonneg : 0 ≤ (star v ⬝ᵥ (sepBaseE1.toMatrix *ᵥ v)).re :=
    hpsd.re_dotProduct_nonneg v
  have hval : (star v ⬝ᵥ (sepBaseE1.toMatrix *ᵥ v)).re = -1 := by
    simp [v, toMatrix_sepBaseE1, sepBaseE1Matrix_apply, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  linarith

/-- Strict state-cone hierarchy $\mathcal{Q} \subsetneq \overline{SEP} - \xi_{NP} \subsetneq
\overline{SEP}$ witnessing Fig. 1(c). -/
theorem dualFrozenTheory_stateCone_strict_between :
    (ProperCone.hermPsdCone (Fin 2 × Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
        (dualFrozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ∧
      (dualFrozenTheory.stateCone : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊂
        (maxSepProperCone (Fin 2) (Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) := by
  refine ⟨⟨?_, fun hsub => ?_⟩, ⟨?_, fun hsub => ?_⟩⟩
  · rw [dualFrozenTheory_stateCone]
    exact hermPsdCone_le_intermediateMaxSepCone
      (Set.singleton_subset_iff.mpr singletState_mem_hermPsdCone)
  · have hE1 : sepBaseE1 ∈ (dualFrozenTheory.stateCone : Set _) := by
      rw [dualFrozenTheory_stateCone]
      change sepBaseE1 ∈ intermediateMaxSepCone (Fin 2) (Fin 2) {singletState}
      rw [mem_intermediateMaxSepCone_iff, Set.forall_mem_singleton]
      exact ⟨sepBaseE1_mem_maxSepProperCone,
        by rw [inner_singletState_sepBaseE1]; norm_num⟩
    exact sepBaseE1_not_mem_hermPsdCone (hsub hE1)
  · rw [dualFrozenTheory_stateCone]
    exact intermediateMaxSepCone_le_maxSepProperCone (Fin 2) (Fin 2) {singletState}
  · have hdisc : frozenDiscardedEffect ∈ (dualFrozenTheory.stateCone : Set _) :=
      hsub frozenDiscardedEffect_mem_maxSepProperCone
    rw [dualFrozenTheory_stateCone] at hdisc
    change frozenDiscardedEffect ∈ intermediateMaxSepCone (Fin 2) (Fin 2) {singletState} at hdisc
    rw [mem_intermediateMaxSepCone_iff, Set.forall_mem_singleton] at hdisc
    linarith [hdisc.2, inner_singletState_frozenDiscardedEffect]

end Papers.arxiv_2107_08675
