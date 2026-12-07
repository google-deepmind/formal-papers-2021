module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, Gautam Sharma, Sibasish
   Ghosh, "Information leak and incompatibility of physical context: A modified approach",
   arXiv:2102.07732 (v3), https://arxiv.org/abs/2102.07732, DOI:
   https://doi.org/10.1103/PhysRevA.104.032225. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Holevo
public import PaperLib.InformationTheory.QuantumEntropy.ParentChannel

/-!
# Modified Information Leak and Parent-Instrument Optimality

This module formalizes Section III.B of Mitra, Sharma, and Ghosh (`arXiv:2102.07732v3`),
defining the outcome probabilities and totalization-guarded conditional post-measurement states of
a quantum instrument, the instrument Holevo quantity, the post-channel Holevo quantity, and the
modified information leak.

We prove nonnegativity of the modified information leak via the Holevo data processing inequality,
establish monotonicity under instrument post-processing and channel concatenation preorder, and
prove both Eve's and Alice's Naimark parent-instrument optimality theorems, showing that parent
instruments minimize information leak for Eve and maximize accessible Holevo information for Alice
independently of the choice of Naimark extension. All results are proved under standard Lean
axioms.
-/

public section

noncomputable section

open QuantumInformation Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_07732

/-! ### Section 1: Instrument Probabilities and Conditional States -/

section ProbabilitiesAndCondStates

/-- The outcome probability `Re(Tr(Φ x ρ))` of outcome `x` when applying instrument `Φ` to state
`ρ`. -/
def instrumentProb {Ω n₁ n₂ : Type*} [Fintype n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (ρ : Matrix n₁ n₁ ℂ) (x : Ω) : ℝ :=
  (Φ x ρ).trace.re

theorem instrumentProb_def {Ω n₁ n₂ : Type*} [Fintype n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) :
    instrumentProb Φ ρ = fun x ↦ (Φ x ρ).trace.re := by rfl

@[simp, grind =]
theorem instrumentProb_apply {Ω n₁ n₂ : Type*} [Fintype n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) (x : Ω) :
    instrumentProb Φ ρ x = (Φ x ρ).trace.re := by rfl

/-- Outcome probabilities of a completely positive map applied to a positive semidefinite matrix
are nonnegative. -/
theorem instrumentProb_nonneg {Ω n₁ n₂ : Type*} [Finite n₁] [Fintype n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {x : Ω}
    (hcp : IsCPMap (Φ x)) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ instrumentProb Φ ρ x := by
  classical
  have hM : (Φ x ρ).PosSemidef := hcp.posSemidef hρ
  rw [instrumentProb_apply, hM.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hM.eigenvalues_nonneg i

/-- The outcome probabilities of a quantum instrument applied to a density matrix sum to `1`. -/
theorem instrumentProb_sum_eq_one {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₁] [Fintype n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ x, instrumentProb Φ ρ x = 1 := by
  simp only [instrumentProb_apply, ← Complex.re_sum, ← Matrix.trace_sum]
  have hsum : ∑ x, Φ x ρ = instrumentChannel Φ ρ := by rw [instrumentChannel_apply]
  rw [hsum, hΦ.isQuantumChannel.trace_eq ρ, hρ.trace, Complex.one_re]

/-- A positive semidefinite complex matrix with zero real trace is the zero matrix. -/
theorem eq_zero_of_posSemidef_re_trace_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace.re = 0) : M = 0 :=
  hM.re_trace_eq_zero_iff.mp htr

/-- The post-measurement conditional state associated to outcome `x` of instrument `Φ` on `ρ`,
totalized to the maximally mixed state `(card n₂)⁻¹ • 1` when the outcome probability vanishes. -/
def instrumentCondState {Ω n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (ρ : Matrix n₁ n₁ ℂ) (x : Ω) : Matrix n₂ n₂ ℂ :=
  if (Φ x ρ).trace.re = 0 then (Fintype.card n₂ : ℝ)⁻¹ • (1 : Matrix n₂ n₂ ℂ)
  else ((Φ x ρ).trace.re)⁻¹ • Φ x ρ

theorem instrumentCondState_def {Ω n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) :
    instrumentCondState Φ ρ = fun x ↦
      if (Φ x ρ).trace.re = 0 then (Fintype.card n₂ : ℝ)⁻¹ • (1 : Matrix n₂ n₂ ℂ)
      else ((Φ x ρ).trace.re)⁻¹ • Φ x ρ := by rfl

@[simp, grind =]
theorem instrumentCondState_apply {Ω n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) (x : Ω) :
    instrumentCondState Φ ρ x =
      if (Φ x ρ).trace.re = 0 then (Fintype.card n₂ : ℝ)⁻¹ • (1 : Matrix n₂ n₂ ℂ)
      else ((Φ x ρ).trace.re)⁻¹ • Φ x ρ := by rfl

/-- On an outcome of strictly positive probability, `instrumentCondState Φ ρ x` equals the
normalized post-measurement state `(Tr(Φ x ρ).re)⁻¹ • Φ x ρ`. -/
theorem instrumentCondState_pos_apply {Ω n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {ρ : Matrix n₁ n₁ ℂ} {x : Ω}
    (hpos : 0 < (Φ x ρ).trace.re) :
    instrumentCondState Φ ρ x = ((Φ x ρ).trace.re)⁻¹ • Φ x ρ := by
  rw [instrumentCondState_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hpos)

/-- On an outcome of zero probability, `instrumentCondState Φ ρ x` defaults to the maximally mixed
state `(card n₂)⁻¹ • 1`. -/
theorem instrumentCondState_zero_apply {Ω n₁ n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {ρ : Matrix n₁ n₁ ℂ} {x : Ω}
    (hzero : (Φ x ρ).trace.re = 0) :
    instrumentCondState Φ ρ x = (Fintype.card n₂ : ℝ)⁻¹ • (1 : Matrix n₂ n₂ ℂ) := by
  rw [instrumentCondState_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hzero h

/-- Every conditional state `instrumentCondState Φ ρ x` of a completely positive map `Φ x` on a
positive semidefinite matrix `ρ` is a density matrix, regardless of whether the outcome
probability vanishes. -/
theorem isDensityMatrix_instrumentCondState {Ω n₁ n₂ : Type*}
    [Finite n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {x : Ω}
    (hcp : IsCPMap (Φ x)) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) :
    (instrumentCondState Φ ρ x).IsDensityMatrix := by
  by_cases h0 : (Φ x ρ).trace.re = 0
  · rw [instrumentCondState_zero_apply h0]
    exact Matrix.isDensityMatrix_inv_card_smul_one
  · have hM : (Φ x ρ).PosSemidef := hcp.posSemidef hρ
    have hpos : 0 < (Φ x ρ).trace.re :=
      hM.re_trace_pos_of_ne_zero fun hM0 ↦ h0 (by simp [hM0])
    rw [instrumentCondState_pos_apply hpos]
    refine isDensityMatrix_iff.mpr ⟨hM.smul (inv_nonneg.mpr hpos.le), ?_⟩
    have hconj : star (Φ x ρ).trace = (Φ x ρ).trace := by
      rw [← Matrix.trace_conjTranspose, hM.isHermitian.eq]
    have him : (Φ x ρ).trace.im = 0 := Complex.conj_eq_iff_im.mp (by simpa using hconj)
    rw [Matrix.trace_smul, Complex.real_smul]
    exact Complex.ext (by simp [him, inv_mul_cancel₀ h0]) (by simp [him])

/-- Scaling the conditional state by its outcome probability recovers `Φ x ρ` without case
splitting on zero-probability outcomes. -/
theorem instrumentProb_smul_instrumentCondState {Ω n₁ n₂ : Type*}
    [Finite n₁] [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {x : Ω}
    (hcp : IsCPMap (Φ x)) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) :
    instrumentProb Φ ρ x • instrumentCondState Φ ρ x = Φ x ρ := by
  by_cases h0 : (Φ x ρ).trace.re = 0
  · have hM0 : Φ x ρ = 0 := eq_zero_of_posSemidef_re_trace_eq_zero (hcp.posSemidef hρ) h0
    rw [instrumentProb_apply, h0, zero_smul, hM0]
  · have hM : (Φ x ρ).PosSemidef := hcp.posSemidef hρ
    have hpos : 0 < (Φ x ρ).trace.re :=
      hM.re_trace_pos_of_ne_zero fun hM0 ↦ h0 (by simp [hM0])
    rw [instrumentProb_apply, instrumentCondState_pos_apply hpos, smul_smul,
      mul_inv_cancel₀ h0, one_smul]

/-- The probability-weighted sum of conditional states equals the average channel output
`instrumentChannel Φ ρ`. -/
theorem sum_instrumentProb_smul_instrumentCondState {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ x, instrumentProb Φ ρ x • instrumentCondState Φ ρ x = instrumentChannel Φ ρ := by
  rw [instrumentChannel_apply]
  exact Finset.sum_congr rfl fun x _ ↦
    instrumentProb_smul_instrumentCondState (hΦ.isCPMap x) hρ.posSemidef

/-- Exact entropy scaling identity for conditional instrument states, valid on all outcomes
including probability-zero outcomes. -/
theorem instrumentProb_mul_vonNeumannEntropy_instrumentCondState {Ω n₁ n₂ : Type*}
    [Finite n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {x : Ω}
    (hcp : IsCPMap (Φ x)) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) :
    instrumentProb Φ ρ x * (instrumentCondState Φ ρ x).vonNeumannEntropy =
      (Φ x ρ).vonNeumannEntropy - Real.negMulLog (instrumentProb Φ ρ x) := by
  have hσ : (instrumentCondState Φ ρ x).IsDensityMatrix :=
    isDensityMatrix_instrumentCondState hcp hρ
  have hsmul := hσ.isHermitian.vonNeumannEntropy_smul (instrumentProb Φ ρ x)
  rw [instrumentProb_smul_instrumentCondState hcp hρ, hσ.re_trace, mul_one] at hsmul
  linarith

/-- Post-channel entropy scaling identity for conditional instrument states, valid on all outcomes
including probability-zero outcomes. -/
theorem instrumentProb_mul_vonNeumannEntropy_map_instrumentCondState {Ω n₁ n₂ n₃ : Type*}
    [Finite n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] [Fintype n₃] [DecidableEq n₃]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} {x : Ω}
    (hcp : IsCPMap (Φ x))
    {Λ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) :
    instrumentProb Φ ρ x * (Λ (instrumentCondState Φ ρ x)).vonNeumannEntropy =
      (Λ (Φ x ρ)).vonNeumannEntropy - Real.negMulLog (instrumentProb Φ ρ x) := by
  have hσ : (Λ (instrumentCondState Φ ρ x)).IsDensityMatrix :=
    hΛ.isDensityMatrix (isDensityMatrix_instrumentCondState hcp hρ)
  have hsmul := hσ.isHermitian.vonNeumannEntropy_smul (instrumentProb Φ ρ x)
  have hmap : instrumentProb Φ ρ x • Λ (instrumentCondState Φ ρ x) = Λ (Φ x ρ) := by
    rw [← Λ.map_smul_of_tower, instrumentProb_smul_instrumentCondState hcp hρ]
  rw [hmap, hσ.re_trace, mul_one] at hsmul
  linarith

end ProbabilitiesAndCondStates

/-! ### Section 2: Instrument Holevo Bounds and Modified Information Leak -/

section HolevoAndLeak

/-- The Holevo quantity of the post-measurement ensemble generated by quantum instrument `Φ` on
state `ρ`. -/
def instrumentHolevo {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₂] [DecidableEq n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) : ℝ :=
  holevoQuantity (instrumentProb Φ ρ) (instrumentCondState Φ ρ)

theorem instrumentHolevo_def {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₂] [DecidableEq n₂]
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) :
    instrumentHolevo Φ ρ = holevoQuantity (instrumentProb Φ ρ) (instrumentCondState Φ ρ) := by
  rfl

/-- The instrument Holevo quantity expressed in terms of the average channel output
`instrumentChannel Φ ρ` and the conditional state entropies. -/
theorem instrumentHolevo_eq_vonNeumannEntropy {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo Φ ρ =
      (instrumentChannel Φ ρ).vonNeumannEntropy -
        ∑ x, instrumentProb Φ ρ x * (instrumentCondState Φ ρ x).vonNeumannEntropy := by
  rw [instrumentHolevo_def, holevoQuantity_def,
    sum_instrumentProb_smul_instrumentCondState hΦ hρ]

/-- Continuous entropy expansion of `instrumentHolevo Φ ρ` avoiding division by outcome
probabilities. -/
theorem instrumentHolevo_eq_vonNeumannEntropy_sub_negMulLog {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo Φ ρ =
      (instrumentChannel Φ ρ).vonNeumannEntropy -
        ∑ x, ((Φ x ρ).vonNeumannEntropy - Real.negMulLog (instrumentProb Φ ρ x)) := by
  have : Nonempty n₂ := (hΦ.isQuantumChannel.isDensityMatrix hρ).nonempty
  rw [instrumentHolevo_eq_vonNeumannEntropy hΦ hρ]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦
    instrumentProb_mul_vonNeumannEntropy_instrumentCondState (hΦ.isCPMap x)
      hρ.posSemidef

/-- The instrument Holevo quantity is nonnegative for every quantum instrument and density
matrix. -/
theorem instrumentHolevo_nonneg {Ω n₁ n₂ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ : IsQuantumInstrument Φ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ instrumentHolevo Φ ρ := by
  have : Nonempty n₂ := (hΦ.isQuantumChannel.isDensityMatrix hρ).nonempty
  exact holevoQuantity_nonneg
    (fun x ↦ instrumentProb_nonneg (hΦ.isCPMap x) hρ.posSemidef)
    (instrumentProb_sum_eq_one hΦ hρ)
    (fun x ↦ (isDensityMatrix_instrumentCondState
      (hΦ.isCPMap x) hρ.posSemidef).posSemidef)

/-- The Holevo quantity of the post-channel ensemble obtained by applying channel `Λ_B` to the
conditional states of instrument `Φ_A` on `ρ`. -/
def postInstrumentHolevo {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ) (ρ : Matrix n₁ n₁ ℂ) : ℝ :=
  holevoQuantity (instrumentProb Φ_A ρ) (fun x ↦ Λ_B (instrumentCondState Φ_A ρ x))

theorem postInstrumentHolevo_def {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ) (ρ : Matrix n₁ n₁ ℂ) :
    postInstrumentHolevo Φ_A Λ_B ρ =
      holevoQuantity (instrumentProb Φ_A ρ) (fun x ↦ Λ_B (instrumentCondState Φ_A ρ x)) := by
  rfl

@[simp]
theorem postInstrumentHolevo_id {Ω n₁ n₂ : Type*} [Fintype Ω] [Fintype n₂] [DecidableEq n₂]
    (Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) :
    postInstrumentHolevo Φ_A LinearMap.id ρ = instrumentHolevo Φ_A ρ := by rfl

/-- The post-channel Holevo quantity expressed via `Λ_B (instrumentChannel Φ_A ρ)` and the
transformed conditional state entropies. -/
theorem postInstrumentHolevo_eq_vonNeumannEntropy {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    (Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A Λ_B ρ =
      (Λ_B (instrumentChannel Φ_A ρ)).vonNeumannEntropy -
        ∑ x, instrumentProb Φ_A ρ x * (Λ_B (instrumentCondState Φ_A ρ x)).vonNeumannEntropy := by
  rw [postInstrumentHolevo_def, holevoQuantity_def]
  have hsum : ∑ x, instrumentProb Φ_A ρ x • Λ_B (instrumentCondState Φ_A ρ x) =
      Λ_B (instrumentChannel Φ_A ρ) := by
    simp_rw [← Λ_B.map_smul_of_tower]
    rw [← map_sum, sum_instrumentProb_smul_instrumentCondState hΦ_A hρ]
  rw [hsum]

/-- Continuous entropy expansion of `postInstrumentHolevo Φ_A Λ_B ρ` avoiding division by outcome
probabilities. -/
theorem postInstrumentHolevo_eq_vonNeumannEntropy_sub_negMulLog {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ_B : IsQuantumChannel Λ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A Λ_B ρ =
      (Λ_B (instrumentChannel Φ_A ρ)).vonNeumannEntropy -
        ∑ x, ((Λ_B (Φ_A x ρ)).vonNeumannEntropy - Real.negMulLog (instrumentProb Φ_A ρ x)) := by
  have : Nonempty n₂ := (hΦ_A.isQuantumChannel.isDensityMatrix hρ).nonempty
  rw [postInstrumentHolevo_eq_vonNeumannEntropy hΦ_A Λ_B hρ]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦
    instrumentProb_mul_vonNeumannEntropy_map_instrumentCondState
      (hΦ_A.isCPMap x) hΛ_B hρ.posSemidef

/-- The post-channel Holevo quantity is nonnegative for every quantum instrument `Φ_A`, quantum
channel `Λ_B`, and density matrix `ρ`. -/
theorem postInstrumentHolevo_nonneg {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ_B : IsQuantumChannel Λ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ postInstrumentHolevo Φ_A Λ_B ρ := by
  have : Nonempty n₂ := (hΦ_A.isQuantumChannel.isDensityMatrix hρ).nonempty
  exact holevoQuantity_nonneg
    (fun x ↦ instrumentProb_nonneg (hΦ_A.isCPMap x) hρ.posSemidef)
    (instrumentProb_sum_eq_one hΦ_A hρ)
    (fun x ↦ hΛ_B.posSemidef (isDensityMatrix_instrumentCondState
      (hΦ_A.isCPMap x) hρ.posSemidef).posSemidef)

/-- Applying a quantum channel `Λ_B` cannot increase the instrument Holevo quantity. -/
theorem postInstrumentHolevo_le {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Λ_B : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ_B : IsQuantumChannel Λ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A Λ_B ρ ≤ instrumentHolevo Φ_A ρ := by
  have : Nonempty n₂ := (hΦ_A.isQuantumChannel.isDensityMatrix hρ).nonempty
  exact hΛ_B.holevoQuantity_le
    (fun x ↦ instrumentProb_nonneg (hΦ_A.isCPMap x) hρ.posSemidef)
    (instrumentProb_sum_eq_one hΦ_A hρ)
    (fun x ↦ isDensityMatrix_instrumentCondState (hΦ_A.isCPMap x) hρ.posSemidef)

/-- The modified information leak `χ(ρ, Φ_A) - χ(ρ, Φ_A, instrumentChannel Φ_B)` caused by
Eve's instrument `Φ_B` following Alice's instrument `Φ_A`. -/
def modifiedInfoLeak {Ω₁ Ω₂ n₁ n₂ n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ))
    (ρ : Matrix n₁ n₁ ℂ) : ℝ :=
  instrumentHolevo Φ_A ρ - postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ

theorem modifiedInfoLeak_def {Ω₁ Ω₂ n₁ n₂ n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ))
    (ρ : Matrix n₁ n₁ ℂ) :
    modifiedInfoLeak Φ_A Φ_B ρ =
      instrumentHolevo Φ_A ρ - postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ := by rfl

/-- Four-term entropy expansion of the modified information leak. -/
theorem modifiedInfoLeak_eq {Ω₁ Ω₂ n₁ n₂ n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    (Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ))
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedInfoLeak Φ_A Φ_B ρ =
      (instrumentChannel Φ_A ρ).vonNeumannEntropy -
        ((instrumentChannel Φ_B).comp (instrumentChannel Φ_A) ρ).vonNeumannEntropy +
        ∑ x, instrumentProb Φ_A ρ x *
          ((instrumentChannel Φ_B) (instrumentCondState Φ_A ρ x)).vonNeumannEntropy -
        ∑ x, instrumentProb Φ_A ρ x * (instrumentCondState Φ_A ρ x).vonNeumannEntropy := by
  rw [modifiedInfoLeak_def, instrumentHolevo_eq_vonNeumannEntropy hΦ_A hρ,
    postInstrumentHolevo_eq_vonNeumannEntropy hΦ_A (instrumentChannel Φ_B) hρ,
    LinearMap.comp_apply]
  ring

/-- The modified information leak is nonnegative for all quantum instruments `Φ_A`, `Φ_B` and
density matrices `ρ`. -/
theorem modifiedInfoLeak_nonneg {Ω₁ Ω₂ n₁ n₂ n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃]
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ_B : IsQuantumInstrument Φ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ modifiedInfoLeak Φ_A Φ_B ρ := by
  rw [modifiedInfoLeak_def, sub_nonneg]
  exact postInstrumentHolevo_le hΦ_A hΦ_B.isQuantumChannel hρ

end HolevoAndLeak

/-! ### Section 3: Data Processing and Instrument Composition -/

section CompositionAndDPI

/-- Data processing monotonicity of `postInstrumentHolevo` under the channel preorder
`Λ₁ ≼ Λ₂`. -/
theorem postInstrumentHolevo_le_of_channelPreorder {Ω n₁ n₂ n₃ n₄ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Λ₁ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    {Λ₂ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ}
    (hΛ₂ : IsQuantumChannel Λ₂) (hpre : ChannelPreorder Λ₁ Λ₂)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A Λ₁ ρ ≤ postInstrumentHolevo Φ_A Λ₂ ρ := by
  have : Nonempty n₂ := (hΦ_A.isQuantumChannel.isDensityMatrix hρ).nonempty
  obtain ⟨Θ, hΘ, rfl⟩ := channelPreorder_iff.mp hpre
  simpa only [postInstrumentHolevo_def, LinearMap.comp_apply] using
    hΘ.holevoQuantity_le
      (fun x ↦ instrumentProb_nonneg (hΦ_A.isCPMap x) hρ.posSemidef)
      (instrumentProb_sum_eq_one hΦ_A hρ)
      (fun x ↦ hΛ₂.isDensityMatrix
        (isDensityMatrix_instrumentCondState (hΦ_A.isCPMap x) hρ.posSemidef))

/-- Concatenation-equivalent channels yield equal `postInstrumentHolevo` values. -/
theorem postInstrumentHolevo_eq_of_channelEquiv {Ω n₁ n₂ n₃ n₄ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Λ₁ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ₁ : IsQuantumChannel Λ₁)
    {Λ₂ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ} (hΛ₂ : IsQuantumChannel Λ₂)
    (heq : ChannelEquiv Λ₁ Λ₂) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A Λ₁ ρ = postInstrumentHolevo Φ_A Λ₂ ρ :=
  le_antisymm
    (postInstrumentHolevo_le_of_channelPreorder hΦ_A hΛ₂ (channelEquiv_iff.mp heq).1 hρ)
    (postInstrumentHolevo_le_of_channelPreorder hΦ_A hΛ₁ (channelEquiv_iff.mp heq).2 hρ)

/-- Post-processing a channel `Λ` by a quantum channel `Θ` cannot increase
`postInstrumentHolevo`. -/
theorem postInstrumentHolevo_comp_le {Ω n₁ n₂ n₃ n₄ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Θ : Matrix n₃ n₃ ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ} (hΘ : IsQuantumChannel Θ)
    {Λ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A (Θ.comp Λ) ρ ≤ postInstrumentHolevo Φ_A Λ ρ :=
  postInstrumentHolevo_le_of_channelPreorder hΦ_A hΛ (channelPreorder_iff.mpr ⟨Θ, hΘ, rfl⟩) hρ

/-- Post-processing Eve's instrument channel `instrumentChannel Φ_B` by a quantum channel `Θ`
cannot increase `postInstrumentHolevo`. -/
theorem postInstrumentHolevo_comp_instrumentChannel {Ω₁ Ω₂ n₁ n₂ n₃ n₄ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Θ : Matrix n₃ n₃ ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ} (hΘ : IsQuantumChannel Θ)
    {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ_B : IsQuantumInstrument Φ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A (Θ.comp (instrumentChannel Φ_B)) ρ ≤
      postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ :=
  postInstrumentHolevo_comp_le hΦ_A hΘ hΦ_B.isQuantumChannel hρ

/-- Post-processing an instrument by a trace-preserving linear map preserves all outcome
probabilities. -/
theorem instrumentProb_composeInstrument {Ω n₁ n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃]
    {Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΘ : ∀ X, (Θ X).trace = X.trace)
    (Φ : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) (x : Ω) :
    instrumentProb (composeInstrument Θ Φ) ρ x = instrumentProb Φ ρ x := by
  simp only [instrumentProb_apply, composeInstrument_apply, hΘ]

/-- Post-processing Alice's instrument `Φ_A` by a trace-preserving map `Θ` turns the post-channel
Holevo quantity `postInstrumentHolevo (composeInstrument Θ Φ_A) Λ_B ρ` into
`postInstrumentHolevo Φ_A (Λ_B.comp Θ) ρ`, including on zero-probability outcomes. -/
theorem postInstrumentHolevo_composeInstrument_eq {Ω n₁ n₂ n₃ n₄ : Type*}
    [Fintype Ω] [Fintype n₂] [DecidableEq n₂]
    [Fintype n₃] [DecidableEq n₃] [Fintype n₄] [DecidableEq n₄]
    {Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΘ : ∀ X, (Θ X).trace = X.trace)
    (Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (Λ_B : Matrix n₃ n₃ ℂ →ₗ[ℂ] Matrix n₄ n₄ ℂ) (ρ : Matrix n₁ n₁ ℂ) :
    postInstrumentHolevo (composeInstrument Θ Φ_A) Λ_B ρ =
      postInstrumentHolevo Φ_A (Λ_B.comp Θ) ρ := by
  rw [postInstrumentHolevo_def, postInstrumentHolevo_def, holevoQuantity_def, holevoQuantity_def]
  have hcond_eq (x : Ω) (h0 : (Φ_A x ρ).trace.re ≠ 0) :
      instrumentCondState (composeInstrument Θ Φ_A) ρ x = Θ (instrumentCondState Φ_A ρ x) := by
    have hL : instrumentCondState (composeInstrument Θ Φ_A) ρ x =
        ((Φ_A x ρ).trace.re)⁻¹ • Θ (Φ_A x ρ) := by
      rw [instrumentCondState_apply, composeInstrument_apply, hΘ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
    have hR : instrumentCondState Φ_A ρ x = ((Φ_A x ρ).trace.re)⁻¹ • Φ_A x ρ := by
      rw [instrumentCondState_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
    rw [hL, hR, Θ.map_smul_of_tower]
  have hsmul (x : Ω) :
      instrumentProb (composeInstrument Θ Φ_A) ρ x •
          Λ_B (instrumentCondState (composeInstrument Θ Φ_A) ρ x) =
        instrumentProb Φ_A ρ x • (Λ_B.comp Θ) (instrumentCondState Φ_A ρ x) := by
    rw [instrumentProb_composeInstrument hΘ]
    by_cases h0 : (Φ_A x ρ).trace.re = 0
    · simp only [instrumentProb_apply, h0, zero_smul]
    · rw [hcond_eq x h0, LinearMap.comp_apply]
  have hent (x : Ω) :
      instrumentProb (composeInstrument Θ Φ_A) ρ x *
          (Λ_B (instrumentCondState (composeInstrument Θ Φ_A) ρ x)).vonNeumannEntropy =
        instrumentProb Φ_A ρ x *
          ((Λ_B.comp Θ) (instrumentCondState Φ_A ρ x)).vonNeumannEntropy := by
    rw [instrumentProb_composeInstrument hΘ]
    by_cases h0 : (Φ_A x ρ).trace.re = 0
    · simp only [instrumentProb_apply, h0, zero_mul]
    · rw [hcond_eq x h0, LinearMap.comp_apply]
  simp_rw [hsmul, hent]

/-- Post-processing Alice's instrument `Φ_A` by a trace-preserving map `Θ` turns its instrument
Holevo quantity into `postInstrumentHolevo Φ_A Θ ρ`, including on zero-probability outcomes. -/
theorem instrumentHolevo_composeInstrument_eq_postInstrumentHolevo {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΘ : ∀ X, (Θ X).trace = X.trace)
    (Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)) (ρ : Matrix n₁ n₁ ℂ) :
    instrumentHolevo (composeInstrument Θ Φ_A) ρ = postInstrumentHolevo Φ_A Θ ρ := by
  rw [← postInstrumentHolevo_id, postInstrumentHolevo_composeInstrument_eq hΘ, LinearMap.id_comp]

/-- Post-processing an instrument by a quantum channel cannot increase its Holevo quantity. -/
theorem instrumentHolevo_composeInstrument_le {Ω n₁ n₂ n₃ : Type*}
    [Fintype Ω] [Fintype n₁] [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    {Θ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ} (hΘ : IsQuantumChannel Θ)
    {Φ_A : Ω → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo (composeInstrument Θ Φ_A) ρ ≤ instrumentHolevo Φ_A ρ := by
  rw [instrumentHolevo_composeInstrument_eq_postInstrumentHolevo hΘ.trace_eq]
  exact postInstrumentHolevo_le hΦ_A hΘ hρ

end CompositionAndDPI

/-! ### Section 4: Eve's and Alice's Parent-Instrument Optimality -/

section ParentInstrumentOptimality

/-- For any `B`-compatible instrument `Φ_B` and any Naimark extension `(V_B, B_hat)` of `B`,
Eve's parent channel maximizes the post-instrument Holevo information over all `B`-compatible
instruments. -/
theorem postInstrumentHolevo_le_naimarkParentChannel {Ω₁ Ω₂ n₁ n₂ k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} {V_B : Matrix k_B n₂ ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hN : IsNaimarkExtension B V_B B_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ_B : IsCompatibleInstrument B Φ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ ≤
      postInstrumentHolevo Φ_A (naimarkParentChannel V_B B_hat) ρ := by
  have : Nonempty n₂ := (hΦ_A.isQuantumChannel.isDensityMatrix hρ).nonempty
  have : Nonempty n₃ := hΦ_B.isQuantumInstrument.isQuantumChannel.nonempty
  have hcomp : IsChannelObservableCompatible (instrumentChannel Φ_B) B :=
    isChannelObservableCompatible_iff.mpr ⟨Φ_B, hΦ_B, rfl⟩
  have hpre : ChannelPreorder (instrumentChannel Φ_B) (naimarkParentChannel V_B B_hat) :=
    hN.isChannelObservableCompatible_iff_channelPreorder.mp hcomp
  exact postInstrumentHolevo_le_of_channelPreorder hΦ_A
    hN.isQuantumChannel_naimarkParentChannel hpre hρ

/-- For any fixed Alice instrument `Φ_A` and any `B`-compatible instrument `Φ_B` of Eve, Eve's
Naimark parent instrument minimizes the modified information leak. -/
theorem modifiedInfoLeak_naimarkParentInstrument_le {Ω₁ Ω₂ n₁ n₂ k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} {V_B : Matrix k_B n₂ ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hN : IsNaimarkExtension B V_B B_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ_B : IsCompatibleInstrument B Φ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ ≤
      modifiedInfoLeak Φ_A Φ_B ρ := by
  rw [modifiedInfoLeak_def, modifiedInfoLeak_def, ← naimarkParentChannel_def]
  exact sub_le_sub_left (postInstrumentHolevo_le_naimarkParentChannel hN hΦ_A hΦ_B hρ) _

/-- Membership form of `modifiedInfoLeak_naimarkParentInstrument_le` over
`compatibleInstruments n₃ B`. -/
theorem modifiedInfoLeak_naimarkParentInstrument_le_of_mem {Ω₁ Ω₂ n₁ n₂ k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} {V_B : Matrix k_B n₂ ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hN : IsNaimarkExtension B V_B B_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)}
    (hΦ_B : Φ_B ∈ compatibleInstruments n₃ B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ ≤
      modifiedInfoLeak Φ_A Φ_B ρ :=
  modifiedInfoLeak_naimarkParentInstrument_le hN hΦ_A (mem_compatibleInstruments_iff.mp hΦ_B) hρ

/-- The modified information leak achieved by Eve's Naimark parent instrument is independent of
the choice of Naimark extension `(V_B, B_hat)` of `B`. -/
theorem modifiedInfoLeak_naimarkParentInstrument_eq_of_isNaimarkExtension
    {Ω₁ Ω₂ n₁ n₂ k₁ k₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {B : Ω₂ → Matrix n₂ n₂ ℂ}
    {V₁ : Matrix k₁ n₂ ℂ} {B₁ : Ω₂ → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension B V₁ B₁)
    {V₂ : Matrix k₂ n₂ ℂ} {B₂ : Ω₂ → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension B V₂ B₂)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    modifiedInfoLeak Φ_A (naimarkParentInstrument V₁ B₁) ρ =
      modifiedInfoLeak Φ_A (naimarkParentInstrument V₂ B₂) ρ :=
  le_antisymm
    (modifiedInfoLeak_naimarkParentInstrument_le hN₁ hΦ_A
      hN₂.isCompatibleInstrument_naimarkParentInstrument hρ)
    (modifiedInfoLeak_naimarkParentInstrument_le hN₂ hΦ_A
      hN₁.isCompatibleInstrument_naimarkParentInstrument hρ)

/-- On the dilation space `k_B` of any Naimark extension `(V_B, B_hat)` of `B`, the supremum of
the post-instrument Holevo quantity over `compatibleInstruments k_B B` equals the value at
`naimarkParentChannel V_B B_hat`. -/
theorem sSup_postInstrumentHolevo_eq_naimarkParentInstrument {Ω₁ Ω₂ n₁ n₂ k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} {V_B : Matrix k_B n₂ ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hN : IsNaimarkExtension B V_B B_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    sSup ((fun Φ_B ↦ postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ) ''
        compatibleInstruments k_B B) =
      postInstrumentHolevo Φ_A (naimarkParentChannel V_B B_hat) ρ := by
  have hmem : postInstrumentHolevo Φ_A (naimarkParentChannel V_B B_hat) ρ ∈
      (fun Φ_B ↦ postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ) ''
        compatibleInstruments k_B B :=
    ⟨naimarkParentInstrument V_B B_hat,
      mem_compatibleInstruments_iff.mpr hN.isCompatibleInstrument_naimarkParentInstrument,
      by rw [naimarkParentChannel_def]⟩
  have hle : ∀ y ∈ (fun Φ_B ↦ postInstrumentHolevo Φ_A (instrumentChannel Φ_B) ρ) ''
      compatibleInstruments k_B B,
      y ≤ postInstrumentHolevo Φ_A (naimarkParentChannel V_B B_hat) ρ := by
    rintro _ ⟨Φ_B, hΦ_B, rfl⟩
    exact postInstrumentHolevo_le_naimarkParentChannel hN hΦ_A
      (mem_compatibleInstruments_iff.mp hΦ_B) hρ
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

/-- On the dilation space `k_B` of any Naimark extension `(V_B, B_hat)` of `B` (in particular
`k_B = Ω₂ × n₂` from `IsPOVM.exists_isNaimarkExtension`), the infimum of the modified information
leak over `compatibleInstruments k_B B` equals the leak of `naimarkParentInstrument V_B B_hat`. -/
theorem sInf_modifiedInfoLeak_eq_naimarkParentInstrument {Ω₁ Ω₂ n₁ n₂ k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k_B] [DecidableEq k_B]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} {V_B : Matrix k_B n₂ ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hN : IsNaimarkExtension B V_B B_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    sInf ((fun Φ_B ↦ modifiedInfoLeak Φ_A Φ_B ρ) '' compatibleInstruments k_B B) =
      modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ := by
  have hmem : modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ ∈
      (fun Φ_B ↦ modifiedInfoLeak Φ_A Φ_B ρ) '' compatibleInstruments k_B B :=
    ⟨naimarkParentInstrument V_B B_hat,
      mem_compatibleInstruments_iff.mpr hN.isCompatibleInstrument_naimarkParentInstrument, rfl⟩
  have hle : ∀ y ∈ (fun Φ_B ↦ modifiedInfoLeak Φ_A Φ_B ρ) '' compatibleInstruments k_B B,
      modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ ≤ y := by
    rintro _ ⟨Φ_B, hΦ_B, rfl⟩
    exact modifiedInfoLeak_naimarkParentInstrument_le_of_mem hN hΦ_A hΦ_B hρ
  exact le_antisymm (csInf_le ⟨_, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

/-- For every POVM `B`, there exists a Naimark extension `(V_B, B_hat)` on `Ω₂ × n₂` whose
parent instrument belongs to `compatibleInstruments (Ω₂ × n₂) B`, minimizes `modifiedInfoLeak`
across all output spaces, and attains the infimum over `compatibleInstruments (Ω₂ × n₂) B`. -/
theorem exists_naimarkParentInstrument_sInf_modifiedInfoLeak_eq {Ω₁ Ω₂ n₁ n₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} (hB : IsPOVM B)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ (V_B : Matrix (Ω₂ × n₂) n₂ ℂ) (B_hat : Ω₂ → Matrix (Ω₂ × n₂) (Ω₂ × n₂) ℂ),
      IsNaimarkExtension B V_B B_hat ∧
      naimarkParentInstrument V_B B_hat ∈ compatibleInstruments (Ω₂ × n₂) B ∧
      (∀ {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
          {Φ_B : Ω₂ → (Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)},
        Φ_B ∈ compatibleInstruments n₃ B →
          modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ ≤
            modifiedInfoLeak Φ_A Φ_B ρ) ∧
      sInf ((fun Φ_B ↦ modifiedInfoLeak Φ_A Φ_B ρ) '' compatibleInstruments (Ω₂ × n₂) B) =
        modifiedInfoLeak Φ_A (naimarkParentInstrument V_B B_hat) ρ := by
  obtain ⟨V_B, B_hat, hN⟩ := hB.exists_isNaimarkExtension
  refine ⟨V_B, B_hat, hN,
    mem_compatibleInstruments_iff.mpr hN.isCompatibleInstrument_naimarkParentInstrument, ?_,
    sInf_modifiedInfoLeak_eq_naimarkParentInstrument hN hΦ_A hρ⟩
  intro n₃ _ _ Φ_B hΦ_B
  exact modifiedInfoLeak_naimarkParentInstrument_le_of_mem hN hΦ_A hΦ_B hρ

/-- For a sharp observable `B`, the infimum of the modified information leak over dimension-
preserving `B`-compatible instruments equals the leak of the Lüders instrument
`luedersInstrument B`. -/
theorem sInf_modifiedInfoLeak_eq_luedersInstrument {Ω₁ Ω₂ n₁ n₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    {B : Ω₂ → Matrix n₂ n₂ ℂ} (hB : IsSharpObservable B)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsQuantumInstrument Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    sInf ((fun Φ_B ↦ modifiedInfoLeak Φ_A Φ_B ρ) '' compatibleInstruments n₂ B) =
      modifiedInfoLeak Φ_A (luedersInstrument B) ρ := by
  rw [luedersInstrument_def]
  exact sInf_modifiedInfoLeak_eq_naimarkParentInstrument hB.isNaimarkExtension_one hΦ_A hρ

/-- For any `A`-compatible instrument `Φ_A` and any Naimark extension `(V_A, A_hat)` of `A`,
Alice's parent instrument `naimarkParentInstrument V_A A_hat` maximizes the instrument Holevo
quantity. -/
theorem instrumentHolevo_le_naimarkParentInstrument {Ω₁ n₁ k_A n₂ : Type*}
    [Fintype Ω₁] [Fintype n₁] [DecidableEq n₁] [Fintype k_A] [DecidableEq k_A]
    [Fintype n₂] [DecidableEq n₂]
    {A : Ω₁ → Matrix n₁ n₁ ℂ} {V_A : Matrix k_A n₁ ℂ} {A_hat : Ω₁ → Matrix k_A k_A ℂ}
    (hNA : IsNaimarkExtension A V_A A_hat)
    {Φ_A : Ω₁ → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)} (hΦ_A : IsCompatibleInstrument A Φ_A)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo Φ_A ρ ≤ instrumentHolevo (naimarkParentInstrument V_A A_hat) ρ := by
  have : Nonempty n₁ := hρ.nonempty
  have : Nonempty n₂ := hΦ_A.isQuantumInstrument.isQuantumChannel.nonempty
  obtain ⟨Θ, hΘ, hfac⟩ := hNA.exists_quantumChannel_comp_naimarkParentInstrument hΦ_A
  have hcomp : Φ_A = composeInstrument Θ (naimarkParentInstrument V_A A_hat) :=
    funext fun x ↦ by rw [composeInstrument_def, hfac x]
  rw [hcomp]
  exact instrumentHolevo_composeInstrument_le hΘ
    hNA.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument hρ

/-- The instrument Holevo quantity achieved by Alice's Naimark parent instrument is independent
of the choice of Naimark extension `(V_A, A_hat)` of `A`. -/
theorem instrumentHolevo_naimarkParentInstrument_eq_of_isNaimarkExtension
    {Ω₁ n₁ k₁ k₂ : Type*}
    [Fintype Ω₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {A : Ω₁ → Matrix n₁ n₁ ℂ}
    {V₁ : Matrix k₁ n₁ ℂ} {A₁ : Ω₁ → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension A V₁ A₁)
    {V₂ : Matrix k₂ n₁ ℂ} {A₂ : Ω₁ → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension A V₂ A₂)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentHolevo (naimarkParentInstrument V₁ A₁) ρ =
      instrumentHolevo (naimarkParentInstrument V₂ A₂) ρ :=
  le_antisymm
    (instrumentHolevo_le_naimarkParentInstrument hN₂
      hN₁.isCompatibleInstrument_naimarkParentInstrument hρ)
    (instrumentHolevo_le_naimarkParentInstrument hN₁
      hN₂.isCompatibleInstrument_naimarkParentInstrument hρ)

/-- On the dilation space `k_A` of any Naimark extension `(V_A, A_hat)` of `A`, the supremum of
the instrument Holevo quantity over `compatibleInstruments k_A A` equals the value at
`naimarkParentInstrument V_A A_hat`. -/
theorem sSup_instrumentHolevo_eq_naimarkParentInstrument {Ω₁ n₁ k_A : Type*}
    [Fintype Ω₁] [Fintype n₁] [DecidableEq n₁] [Fintype k_A] [DecidableEq k_A]
    {A : Ω₁ → Matrix n₁ n₁ ℂ} {V_A : Matrix k_A n₁ ℂ} {A_hat : Ω₁ → Matrix k_A k_A ℂ}
    (hNA : IsNaimarkExtension A V_A A_hat)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    sSup ((fun Φ_A ↦ instrumentHolevo Φ_A ρ) '' compatibleInstruments k_A A) =
      instrumentHolevo (naimarkParentInstrument V_A A_hat) ρ := by
  have hmem : instrumentHolevo (naimarkParentInstrument V_A A_hat) ρ ∈
      (fun Φ_A ↦ instrumentHolevo Φ_A ρ) '' compatibleInstruments k_A A :=
    ⟨naimarkParentInstrument V_A A_hat,
      mem_compatibleInstruments_iff.mpr hNA.isCompatibleInstrument_naimarkParentInstrument, rfl⟩
  have hle : ∀ y ∈ (fun Φ_A ↦ instrumentHolevo Φ_A ρ) '' compatibleInstruments k_A A,
      y ≤ instrumentHolevo (naimarkParentInstrument V_A A_hat) ρ := by
    rintro _ ⟨Φ_A, hΦ_A, rfl⟩
    exact instrumentHolevo_le_naimarkParentInstrument hNA
      (mem_compatibleInstruments_iff.mp hΦ_A) hρ
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

/-- The optimal modified information leak `I^H_c(ρ, I_A, I_B)` when Alice uses the Naimark
parent instrument `(V_A, A_hat)` and Eve uses the Naimark parent instrument `(V_B, B_hat)`. -/
def optimalInfoLeak {Ω₁ Ω₂ n₁ k_A k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁]
    [Fintype k_A] [DecidableEq k_A] [Fintype k_B] [DecidableEq k_B]
    (V_A : Matrix k_A n₁ ℂ) (A_hat : Ω₁ → Matrix k_A k_A ℂ)
    (V_B : Matrix k_B k_A ℂ) (B_hat : Ω₂ → Matrix k_B k_B ℂ)
    (ρ : Matrix n₁ n₁ ℂ) : ℝ :=
  modifiedInfoLeak (naimarkParentInstrument V_A A_hat) (naimarkParentInstrument V_B B_hat) ρ

theorem optimalInfoLeak_def {Ω₁ Ω₂ n₁ k_A k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁]
    [Fintype k_A] [DecidableEq k_A] [Fintype k_B] [DecidableEq k_B]
    (V_A : Matrix k_A n₁ ℂ) (A_hat : Ω₁ → Matrix k_A k_A ℂ)
    (V_B : Matrix k_B k_A ℂ) (B_hat : Ω₂ → Matrix k_B k_B ℂ)
    (ρ : Matrix n₁ n₁ ℂ) :
    optimalInfoLeak V_A A_hat V_B B_hat ρ =
      modifiedInfoLeak (naimarkParentInstrument V_A A_hat)
        (naimarkParentInstrument V_B B_hat) ρ := by rfl

/-- The optimal modified information leak is nonnegative whenever `(V_A, A_hat)` and
`(V_B, B_hat)` are Naimark extensions and `ρ` is a density matrix. -/
theorem optimalInfoLeak_nonneg {Ω₁ Ω₂ n₁ k_A k_B : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [DecidableEq n₁]
    [Fintype k_A] [DecidableEq k_A] [Fintype k_B] [DecidableEq k_B]
    {A : Ω₁ → Matrix n₁ n₁ ℂ} {V_A : Matrix k_A n₁ ℂ} {A_hat : Ω₁ → Matrix k_A k_A ℂ}
    (hNA : IsNaimarkExtension A V_A A_hat)
    {B : Ω₂ → Matrix k_A k_A ℂ} {V_B : Matrix k_B k_A ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNB : IsNaimarkExtension B V_B B_hat)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ optimalInfoLeak V_A A_hat V_B B_hat ρ :=
  modifiedInfoLeak_nonneg
    hNA.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument
    hNB.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument hρ

/-- The optimal modified information leak is independent of Eve's choice of Naimark extension
`(V_B, B_hat)` for `B`. -/
theorem optimalInfoLeak_eq_of_isNaimarkExtension {Ω₁ Ω₂ n₁ k_A k₁ k₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [DecidableEq n₁]
    [Fintype k_A] [DecidableEq k_A]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    {A : Ω₁ → Matrix n₁ n₁ ℂ} {V_A : Matrix k_A n₁ ℂ} {A_hat : Ω₁ → Matrix k_A k_A ℂ}
    (hNA : IsNaimarkExtension A V_A A_hat)
    {B : Ω₂ → Matrix k_A k_A ℂ}
    {V₁ : Matrix k₁ k_A ℂ} {B₁ : Ω₂ → Matrix k₁ k₁ ℂ} (hN₁ : IsNaimarkExtension B V₁ B₁)
    {V₂ : Matrix k₂ k_A ℂ} {B₂ : Ω₂ → Matrix k₂ k₂ ℂ} (hN₂ : IsNaimarkExtension B V₂ B₂)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    optimalInfoLeak V_A A_hat V₁ B₁ ρ = optimalInfoLeak V_A A_hat V₂ B₂ ρ :=
  modifiedInfoLeak_naimarkParentInstrument_eq_of_isNaimarkExtension hN₁ hN₂
    hNA.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument hρ

/-- Given Alice's rational choice of a Naimark parent instrument for `A`, Eve's Naimark parent
instrument for `B` minimizes the modified information leak over all `B`-compatible instruments
`Φ_B`. -/
theorem optimalInfoLeak_le {Ω₁ Ω₂ n₁ k_A k_B n₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n₁] [DecidableEq n₁]
    [Fintype k_A] [DecidableEq k_A]
    [Fintype k_B] [DecidableEq k_B] [Fintype n₃] [DecidableEq n₃]
    {A : Ω₁ → Matrix n₁ n₁ ℂ} {V_A : Matrix k_A n₁ ℂ} {A_hat : Ω₁ → Matrix k_A k_A ℂ}
    (hNA : IsNaimarkExtension A V_A A_hat)
    {B : Ω₂ → Matrix k_A k_A ℂ} {V_B : Matrix k_B k_A ℂ} {B_hat : Ω₂ → Matrix k_B k_B ℂ}
    (hNB : IsNaimarkExtension B V_B B_hat)
    {Φ_B : Ω₂ → (Matrix k_A k_A ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)} (hΦ_B : IsCompatibleInstrument B Φ_B)
    {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    optimalInfoLeak V_A A_hat V_B B_hat ρ ≤
      modifiedInfoLeak (naimarkParentInstrument V_A A_hat) Φ_B ρ := by
  rw [optimalInfoLeak_def]
  exact modifiedInfoLeak_naimarkParentInstrument_le hNB
    hNA.isCompatibleInstrument_naimarkParentInstrument.isQuantumInstrument hΦ_B hρ

/-- For sharp observables `A` and `B` realized via identity isometries, `optimalInfoLeak` reduces
to the modified information leak of their Lüders instruments. -/
theorem optimalInfoLeak_one_eq_luedersInstrument {Ω₁ Ω₂ n : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]
    (A : Ω₁ → Matrix n n ℂ) (B : Ω₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    optimalInfoLeak (1 : Matrix n n ℂ) A (1 : Matrix n n ℂ) B ρ =
      modifiedInfoLeak (luedersInstrument A) (luedersInstrument B) ρ := by
  simp only [optimalInfoLeak_def, luedersInstrument_def]

end ParentInstrumentOptimality

end Papers.arxiv_2102_07732
