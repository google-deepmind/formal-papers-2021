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

public import Papers.arxiv_2102_07732.MemoryContext

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Memory-Assisted Example 2, Wootters Concurrence, and Conjecture 1

This module formalizes the bipartite qubit memory example (Section IV, Example 2,
Equations (33)–(35)), the `σ_y`-eigenbasis closed forms, Wootters concurrence, Figure 1
(`Plot.pdf`) verification, and the disproof and family-restricted repair of Conjecture 1 from
Mitra, Sharma, and Ghosh (`arXiv:2102.07732v3`) under standard Lean axioms.

## Main declarations

- **General Example 2 (Eqs. (33)–(35))**: `example2Ket`, `example2State`,
  `isDensityMatrix_example2State`, `partialTraceRight_example2State`,
  `partialTraceLeft_example2State`, `exists_example2_sigmaA_discrepancy`,
  `memPostState₂_example2State`, and `leakageDiff_example2State`.
- **Special case (`σ_y` eigenbasis, `α = 1/4`, `β = 3/4`, `p ∈ [1/2, 1]`)**:
  `pauliYMatrix`, `pauliYUnit`, `example2YState`, `example2LeakageDiffClosed`,
  `example2InitMutualInfoClosed`, `woottersHermitian`, `woottersConcurrence`,
  `example2ConcurrenceClosed`, `concurrenceThreshold`, the exact bridge theorems
  `leakageDiff_example2YState_eq`, `quantumMutualInformation_example2YState_eq`,
  `woottersConcurrence_example2YState_eq`, monotonicity/threshold theorems, and the Figure 1
  errata `plot_not_normalized` and `leakageDiff_not_function_of_concurrence`.
- **Conjecture 1**: `MemoryCorrelationLeakageConjecture`, its disproof
  `not_memoryCorrelationLeakageConjecture`, and the valid family-restricted monotonicity theorem
  `example2_leakage_antitone_in_mutualInfo`.
-/

public section

noncomputable section

open QuantumInformation Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2102_07732

/-! ### Private Helpers -/

section Helpers

private lemma mul_conjTranspose_eq_one_of {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).mp hU

private lemma isHermitian_partialTraceRight {m n : Type*} [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) : M.partialTraceRight.IsHermitian := by
  ext i j; simp only [conjTranspose_apply, Matrix.partialTraceRight_apply]; rw [star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ congrFun₂ hM.eq (i, k) (j, k)

private lemma luedersChannel_pauliZPOVM_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    luedersChannel pauliZPOVM M = ∑ i : Fin 2, M i i • pauliZPOVM i := by
  rw [isRankOneSharpObservable_pauliZPOVM.isSharpObservable.luedersChannel_apply]
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZPOVM_apply, Fin.sum_univ_two]

private lemma luedersChannel_pauliX_pauliZ (S : Matrix (Fin 2) (Fin 2) ℂ) :
    luedersChannel pauliXPOVM (luedersChannel pauliZPOVM S) =
      S.trace • ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [luedersChannel_pauliZPOVM_eq, map_sum]
  simp_rw [map_smul, luedersChannel_pauliXPOVM_pauliZPOVM, ← Finset.sum_smul]
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma partialTraceRight_kronecker_conj {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUM : U_Mᴴ * U_M = 1) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((U_A ⊗ₖ U_M) * M * (U_A ⊗ₖ U_M)ᴴ).partialTraceRight = U_A * M.partialTraceRight * U_Aᴴ := by
  ext a b
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, star_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  calc (∑ x : Fin 2 × Fin 2, ∑ m : Fin 2, ∑ y : Fin 2 × Fin 2,
        U_A a y.1 * U_M m y.2 * M y x * (star (U_M m x.2) * star (U_A b x.1)))
      = ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        U_A a y.1 * M y x * star (U_A b x.1) * ((U_Mᴴ * U_M) x.2 y.2) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = _ := by simp [hUM, Fintype.sum_prod_type]; ring

private lemma partialTraceLeft_kronecker_conj {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((U_A ⊗ₖ U_M) * M * (U_A ⊗ₖ U_M)ᴴ).partialTraceLeft = U_M * M.partialTraceLeft * U_Mᴴ := by
  ext m₁ m₂
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, star_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  calc (∑ x : Fin 2 × Fin 2, ∑ a : Fin 2, ∑ y : Fin 2 × Fin 2,
        U_A a y.1 * U_M m₁ y.2 * M y x * (star (U_M m₂ x.2) * star (U_A a x.1)))
      = ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        U_M m₁ y.2 * M y x * star (U_M m₂ x.2) * ((U_Aᴴ * U_A) x.1 y.1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by simp [hUA, Fintype.sum_prod_type]; ring

private lemma cfc_realSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (cfc Real.sqrt M).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]; exact cfc_predicate Real.sqrt M

private lemma cfc_realSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : cfc Real.sqrt M * cfc Real.sqrt M = M := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ M) := M.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt M hcont hcont]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) M = cfc (fun x : ℝ ↦ x) M :=
    cfc_congr fun x hx ↦
      Real.mul_self_sqrt ((spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hM)) hx)
  rw [hcongr, cfc_id' ℝ M hM.1.isSelfAdjoint]

private lemma negMulLog_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a / b) = (a / b) * (Real.log b - Real.log a) := by
  rw [Real.negMulLog_def]; dsimp only; rw [Real.log_div ha.ne' hb.ne']; ring

private lemma sqrt_sq_complex {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma sq_sqrt2_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma pow_four_sqrt2_complex : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt2_complex]; norm_num

private lemma diagonal_eigenvalues_multiset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hΔ : (Matrix.diagonal fun k ↦ (d k : ℂ)).IsHermitian) :
    Finset.univ.val.map hΔ.eigenvalues = Finset.univ.val.map d := by
  have hchar : (Finset.univ.val.map fun k ↦
        Polynomial.X - Polynomial.C (hΔ.eigenvalues k : ℂ)).prod =
      (Finset.univ.val.map fun k ↦ Polynomial.X - Polynomial.C (d k : ℂ)).prod :=
    hΔ.charpoly_eq.symm.trans (Matrix.charpoly_diagonal fun k ↦ (d k : ℂ))
  have hroots := congrArg Polynomial.roots hchar
  have hf (f : ι → ℝ) : (Finset.univ.val.map fun k ↦ Polynomial.X - Polynomial.C (f k : ℂ)) =
      ((Finset.univ.val.map f).map Complex.ofReal).map (fun a ↦ Polynomial.X - Polynomial.C a) := by
    simp [Multiset.map_map]
  rw [hf, hf, Polynomial.roots_multiset_prod_X_sub_C,
    Polynomial.roots_multiset_prod_X_sub_C] at hroots
  exact Multiset.map_injective Complex.ofReal_injective hroots

private def bellEvenIso : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun (a, m) k ↦
  if k = 0 then (if a = 0 ∧ m = 0 then 1 else 0) else (if a = 1 ∧ m = 1 then 1 else 0)

private def bellOddIso : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun (a, m) k ↦
  if k = 0 then (if a = 0 ∧ m = 1 then 1 else 0) else (if a = 1 ∧ m = 0 then 1 else 0)

private def bellEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun | Sum.inl 0 => (0, 0) | Sum.inl 1 => (1, 1) | Sum.inr 0 => (0, 1) | Sum.inr 1 => (1, 0)
  invFun | (0, 0) => Sum.inl 0 | (1, 1) => Sum.inl 1 | (0, 1) => Sum.inr 0 | (1, 0) => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, m⟩; fin_cases a <;> fin_cases m <;> rfl

private lemma bellEvenIso_conj_mul : bellEvenIsoᴴ * bellEvenIso = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bellEvenIso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma bellOddIso_conj_mul : bellOddIsoᴴ * bellOddIso = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bellOddIso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma bellEven_conj_odd : bellEvenIsoᴴ * bellOddIso = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bellEvenIso, bellOddIso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma bellOdd_conj_even : bellOddIsoᴴ * bellEvenIso = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bellEvenIso, bellOddIso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
private lemma bellIso_sum_proj : bellEvenIso * bellEvenIsoᴴ + bellOddIso * bellOddIsoᴴ = 1 := by
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
    simp [bellEvenIso, bellOddIso, Matrix.mul_apply, Fin.sum_univ_two]

private lemma bellDecomp_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bellEvenIso * A₁ * bellEvenIsoᴴ + bellOddIso * A₂ * bellOddIsoᴴ) *
        (bellEvenIso * B₁ * bellEvenIsoᴴ + bellOddIso * B₂ * bellOddIsoᴴ) =
      bellEvenIso * (A₁ * B₁) * bellEvenIsoᴴ + bellOddIso * (A₂ * B₂) * bellOddIsoᴴ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc bellEvenIsoᴴ bellEvenIso, ← Matrix.mul_assoc bellEvenIsoᴴ bellOddIso,
    ← Matrix.mul_assoc bellOddIsoᴴ bellEvenIso, ← Matrix.mul_assoc bellOddIsoᴴ bellOddIso,
    bellEvenIso_conj_mul, bellOddIso_conj_mul, bellEven_conj_odd, bellOdd_conj_even,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

private lemma bellDecomp_reindex (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bellEvenIso * A₁ * bellEvenIsoᴴ + bellOddIso * A₂ * bellOddIsoᴴ).reindex
        bellEquiv.symm bellEquiv.symm = Matrix.fromBlocks A₁ 0 0 A₂ := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [bellEquiv, bellEvenIso, bellOddIso, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two]

private lemma bellDecomp_charpoly (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bellEvenIso * A₁ * bellEvenIsoᴴ + bellOddIso * A₂ * bellOddIsoᴴ).charpoly =
      A₁.charpoly * A₂.charpoly := by
  rw [← Matrix.charpoly_reindex bellEquiv.symm, bellDecomp_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂]

end Helpers

/-! ### Section IV, Example 2: General Setup (Eqs. (33)–(35)) -/

section Example2General

/-- The entangled pure state `|ψ_{in,M}⟩ = √α' |λ₁⟩|λ'₁⟩ + √β' |λ₂⟩|λ'₂⟩` in Example 2, where
the columns of `U_A` and `U_M` specify the eigenbases of `σ_{in}` and `σ_M`. -/
def example2Ket (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (α' β' : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun (a, m) ↦
    (Real.sqrt α' : ℂ) * U_A a 0 * U_M m 0 + (Real.sqrt β' : ℂ) * U_A a 1 * U_M m 1

theorem example2Ket_def : example2Ket = fun U_A U_M α' β' (a, m) ↦
    (Real.sqrt α' : ℂ) * U_A a 0 * U_M m 0 + (Real.sqrt β' : ℂ) * U_A a 1 * U_M m 1 := by rfl

@[simp, grind =]
theorem example2Ket_apply (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (α' β' : ℝ)
    (x : Fin 2 × Fin 2) : example2Ket U_A U_M α' β' x =
      (Real.sqrt α' : ℂ) * U_A x.1 0 * U_M x.2 0 +
        (Real.sqrt β' : ℂ) * U_A x.1 1 * U_M x.2 1 := by rfl

/-- The initial bipartite Werner-like memory state
`σ_{in,M} = p |ψ_{in,M}⟩⟨ψ_{in,M}| + ((1 - p)/4) I` in Example 2. -/
def example2State (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (p α' β' : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  p • vecMulVec (example2Ket U_A U_M α' β') (star (example2Ket U_A U_M α' β')) +
    ((1 - p) / 4 : ℝ) • 1

theorem example2State_def : example2State = fun U_A U_M p α' β' ↦
    p • vecMulVec (example2Ket U_A U_M α' β') (star (example2Ket U_A U_M α' β')) +
      ((1 - p) / 4 : ℝ) • 1 := by rfl

@[simp, grind =]
theorem example2State_apply (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (p α' β' : ℝ)
    (x y : Fin 2 × Fin 2) : example2State U_A U_M p α' β' x y =
      (p : ℂ) * (example2Ket U_A U_M α' β' x * star (example2Ket U_A U_M α' β' y)) +
        (((1 - p) / 4 : ℝ) : ℂ) * (if x = y then 1 else 0) := by
  simp [example2State, vecMulVec_apply, Complex.real_smul, Matrix.one_apply]

private def example2BaseKet (α' β' : ℝ) (x : Fin 2 × Fin 2) : ℂ :=
  if x = (0, 0) then (Real.sqrt α' : ℂ) else if x = (1, 1) then (Real.sqrt β' : ℂ) else 0

private def example2BaseState (p α' β' : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  p • vecMulVec (example2BaseKet α' β') (star (example2BaseKet α' β')) + ((1 - p) / 4 : ℝ) • 1

private lemma example2Ket_eq_mulVec (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (α' β' : ℝ) :
    example2Ket U_A U_M α' β' = (U_A ⊗ₖ U_M) *ᵥ example2BaseKet α' β' := by
  ext ⟨a, m⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    example2BaseKet, kroneckerMap_apply]; ring

private lemma example2State_eq_conj {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (hUM : U_Mᴴ * U_M = 1) (p α' β' : ℝ) :
    example2State U_A U_M p α' β' =
      (U_A ⊗ₖ U_M) * example2BaseState p α' β' * (U_A ⊗ₖ U_M)ᴴ := by
  let W := U_A ⊗ₖ U_M
  have hWW : W * Wᴴ = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      mul_conjTranspose_eq_one_of hUA, mul_conjTranspose_eq_one_of hUM, Matrix.one_kronecker_one]
  have hket : vecMulVec (example2Ket U_A U_M α' β') (star (example2Ket U_A U_M α' β')) =
      W * vecMulVec (example2BaseKet α' β') (star (example2BaseKet α' β')) * Wᴴ := by
    rw [example2Ket_eq_mulVec]; ext x y
    simp only [vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, Complex.star_def, map_sum, map_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [example2State_def, example2BaseState, Matrix.mul_add, Matrix.add_mul, ← Complex.coe_smul,
    Matrix.mul_smul, Matrix.smul_mul, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hWW, Complex.coe_smul, Complex.coe_smul, ← hket]

/-- For unitaries `U_A`, `U_M` and parameters `p ∈ [0, 1]`, `α', β' ≥ 0` with `α' + β' = 1`,
`example2State U_A U_M p α' β'` is a bipartite density matrix. -/
theorem isDensityMatrix_example2State {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (hUM : U_Mᴴ * U_M = 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α' β' : ℝ} (hα0 : 0 ≤ α') (hβ0 : 0 ≤ β') (hsum : α' + β' = 1) :
    (example2State U_A U_M p α' β').IsDensityMatrix := by
  rw [example2State_eq_conj hUA hUM]
  have hW : (U_A ⊗ₖ U_M)ᴴ * (U_A ⊗ₖ U_M) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA, hUM,
      Matrix.one_kronecker_one]
  refine (isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW).mpr
    (Matrix.isDensityMatrix_iff.mpr ⟨((posSemidef_vecMulVec_self_star _).smul hp0).add
      (PosSemidef.one.smul (by linarith)), ?_⟩)
  have htr_ket :
      (vecMulVec (example2BaseKet α' β') (star (example2BaseKet α' β'))).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, example2BaseKet, Prod.mk.injEq, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα0, Real.mul_self_sqrt hβ0]
    norm_num; exact_mod_cast hsum
  rw [example2BaseState, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_ket,
    Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
  simp only [Complex.real_smul, mul_one]; norm_cast; ring

/-- The input marginal `Tr_M[σ_{in,M}]` of `example2State` equals
`U_A * diagonal ![p * α' + (1 - p) / 2, p * β' + (1 - p) / 2] * U_Aᴴ` (Eqs. (33)–(34)). -/
theorem partialTraceRight_example2State {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (hUM : U_Mᴴ * U_M = 1) (p : ℝ)
    {α' β' : ℝ} (hα0 : 0 ≤ α') (hβ0 : 0 ≤ β') :
    (example2State U_A U_M p α' β').partialTraceRight =
      U_A * Matrix.diagonal ![(p * α' + (1 - p) / 2 : ℂ), (p * β' + (1 - p) / 2 : ℂ)] *
        U_Aᴴ := by
  rw [example2State_eq_conj hUA hUM, partialTraceRight_kronecker_conj hUM]
  congr 2; ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.partialTraceRight_apply, example2BaseState, example2BaseKet, vecMulVec_apply,
      Fin.sum_univ_two, Complex.real_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hα0,
      Real.mul_self_sqrt hβ0] <;> ring

/-- The memory marginal `Tr_A[σ_{in,M}]` of `example2State` equals
`U_M * diagonal ![p * α' + (1 - p) / 2, p * β' + (1 - p) / 2] * U_Mᴴ`. -/
theorem partialTraceLeft_example2State {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (hUM : U_Mᴴ * U_M = 1) (p : ℝ)
    {α' β' : ℝ} (hα0 : 0 ≤ α') (hβ0 : 0 ≤ β') :
    (example2State U_A U_M p α' β').partialTraceLeft =
      U_M * Matrix.diagonal ![(p * α' + (1 - p) / 2 : ℂ), (p * β' + (1 - p) / 2 : ℂ)] *
        U_Mᴴ := by
  rw [example2State_eq_conj hUA hUM, partialTraceLeft_kronecker_conj hUA]
  congr 2; ext m₁ m₂; fin_cases m₁ <;> fin_cases m₂ <;>
    simp [Matrix.partialTraceLeft_apply, example2BaseState, example2BaseKet, vecMulVec_apply,
      Fin.sum_univ_two, Complex.real_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hα0,
      Real.mul_self_sqrt hβ0] <;> ring

/-- The true post-`pauliZPOVM` marginal `σ_A = Tr_M[memPostState₁ pauliZPOVM σ]` equals
`∑ i, memCondProb pauliZPOVM σ i • pauliZPOVM i` for every Hermitian bipartite matrix `σ`. -/
theorem partialTraceRight_memPostState₁_pauliZPOVM {n_M : Type*} [Fintype n_M]
    {σ_in_M : Matrix (Fin 2 × n_M) (Fin 2 × n_M) ℂ} (hσ : σ_in_M.IsHermitian) :
    (memPostState₁ pauliZPOVM σ_in_M).partialTraceRight =
      ∑ i : Fin 2, memCondProb pauliZPOVM σ_in_M i • pauliZPOVM i := by
  have hZ := isRankOneSharpObservable_pauliZPOVM
  rw [partialTraceRight_memPostState₁, luedersChannel_pauliZPOVM_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprob : ((memCondProb pauliZPOVM σ_in_M i : ℝ) : ℂ) = σ_in_M.partialTraceRight i i := by
    have htr :
        (σ_in_M.partialTraceRight * pauliZPOVM i).trace = σ_in_M.partialTraceRight i i := by
      fin_cases i <;> simp [Matrix.trace, Matrix.mul_apply, pauliZPOVM_apply, Fin.sum_univ_two]
    rw [memCondProb_eq hZ.isSharpObservable, ← htr,
      hZ.isSharpObservable.isPOVM.trace_mul_eq_ofReal_re (isHermitian_partialTraceRight hσ) i]
    exact Complex.ofReal_re _ |>.symm ▸ rfl
  rw [← Complex.coe_smul, hprob]

/-- **Erratum #3 (`arXiv:2102.07732v3`, Sec. IV Example 2)**: the paper claims
`σ_A = p ∑ i p'_i |i⟩⟨i| + ((1 - p)/2) I`, whereas the true post-`S_z` marginal is
`∑ i p'_i |i⟩⟨i|`. At `U_A = 1`, `U_M = 1`, `p = 1/2`, `α' = 1`, `β' = 0`, the true `(0,0)`
entry is `3/4` while the claimed `(0,0)` entry is `5/8`. -/
theorem exists_example2_sigmaA_discrepancy :
    ∃ (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (p α' β' : ℝ),
      U_Aᴴ * U_A = 1 ∧ U_Mᴴ * U_M = 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
      0 ≤ α' ∧ 0 ≤ β' ∧ α' + β' = 1 ∧
      let σ := example2State U_A U_M p α' β'
      let σ_A_true := (memPostState₁ pauliZPOVM σ).partialTraceRight
      let σ_A_claimed :=
        p • (∑ i : Fin 2, memCondProb pauliZPOVM σ i • pauliZPOVM i) +
          ((1 - p) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      σ_A_true = ∑ i : Fin 2, memCondProb pauliZPOVM σ i • pauliZPOVM i ∧
      σ_A_true 0 0 = (3 / 4 : ℂ) ∧ σ_A_claimed 0 0 = (5 / 8 : ℂ) ∧ σ_A_true ≠ σ_A_claimed := by
  let σ := example2State 1 1 (2⁻¹ : ℝ) 1 0
  have hσ : σ.IsDensityMatrix := isDensityMatrix_example2State (by simp) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hprob0 : memCondProb pauliZPOVM σ 0 = 3 / 4 := by
    rw [memCondProb_eq isRankOneSharpObservable_pauliZPOVM.isSharpObservable,
      partialTraceRight_example2State (by simp) (by simp) (2⁻¹) (by norm_num) (by norm_num)]
    simp [Matrix.trace, Matrix.mul_apply, pauliZPOVM_apply, Fin.sum_univ_two]; norm_num
  have htrue := partialTraceRight_memPostState₁_pauliZPOVM hσ.isHermitian
  have h00_true : (memPostState₁ pauliZPOVM σ).partialTraceRight 0 0 = (3 / 4 : ℂ) := by
    rw [htrue]; simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Fin.sum_univ_two, hprob0, pauliZPOVM_apply, Matrix.single_apply, Fin.isValue]; norm_num
  have h00_claimed :
      ((2⁻¹ : ℝ) • (∑ i : Fin 2, memCondProb pauliZPOVM σ i • pauliZPOVM i) +
        ((1 - (2⁻¹ : ℝ)) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = (5 / 8 : ℂ) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Fin.sum_univ_two, hprob0,
      pauliZPOVM_apply, Matrix.single_apply, Matrix.one_apply, Fin.isValue]; norm_num
  refine ⟨1, 1, 2⁻¹, 1, 0, by simp, by simp, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, htrue, h00_true, h00_claimed, fun h ↦ ?_⟩
  have h00 := congrFun₂ h 0 0; rw [h00_true, h00_claimed] at h00; norm_num at h00

/-- After Alice measures `pauliZPOVM` and Eve measures `pauliXPOVM` on any bipartite matrix `M`,
the joint post-measurement state decouples into `((2⁻¹ : ℝ) • 1) ⊗ₖ M.partialTraceLeft`. -/
theorem memPostState₂_pauliZ_pauliX {n_M : Type*}
    (M : Matrix (Fin 2 × n_M) (Fin 2 × n_M) ℂ) :
    memPostState₂ pauliZPOVM pauliXPOVM M =
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ M.partialTraceLeft := by
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
  have hslice : (Matrix.of fun i j ↦ memPostState₁ pauliZPOVM M (i, m₁) (j, m₂)) =
      luedersChannel pauliZPOVM (Matrix.of fun i j ↦ M (i, m₁) (j, m₂)) := by
    ext i j; simp [memPostState₁_apply]
  rw [memPostState₂_apply, hslice, luedersChannel_pauliX_pauliZ, kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm]
  congr 1; simp [Matrix.trace, Matrix.partialTraceLeft_apply]

/-- After `pauliZPOVM` followed by `pauliXPOVM`, `example2State` collapses to the product state
`((2⁻¹ : ℝ) • 1) ⊗ₖ (example2State ...).partialTraceLeft`. -/
theorem memPostState₂_example2State (U_A U_M : Matrix (Fin 2) (Fin 2) ℂ) (p α' β' : ℝ) :
    memPostState₂ pauliZPOVM pauliXPOVM (example2State U_A U_M p α' β') =
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        (example2State U_A U_M p α' β').partialTraceLeft :=
  memPostState₂_pauliZ_pauliX _

/-- General form of **Equation (35)** for `X = pauliZPOVM` and `Y = pauliXPOVM`: on every
bipartite density matrix `σ`, `sharpModifiedIPC σ.partialTraceRight pauliZPOVM pauliXPOVM -
modifiedIPCMemory σ pauliZPOVM pauliXPOVM = I(A : M)_{ρ_{AM}}`. -/
theorem leakageDiff_eq_quantumMutualInformation_of_pauliZ_pauliX {n_M : Type*}
    [Fintype n_M] [DecidableEq n_M] {σ : Matrix (Fin 2 × n_M) (Fin 2 × n_M) ℂ}
    (hσ : σ.IsDensityMatrix) :
    sharpModifiedIPC σ.partialTraceRight pauliZPOVM pauliXPOVM -
        modifiedIPCMemory σ pauliZPOVM pauliXPOVM =
      quantumMutualInformation (memPostState₁ pauliZPOVM σ) := by
  have hZ := isRankOneSharpObservable_pauliZPOVM
  let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hτ : τ.IsDensityMatrix := by
    rw [show τ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp [τ]]
    exact Matrix.isDensityMatrix_inv_card_smul_one
  have hM := isDensityMatrix_partialTraceLeft hσ
  have hpost₂ := memPostState₂_pauliZ_pauliX σ
  rw [sharpModifiedIPC_sub_modifiedIPCMemory_eq hσ hZ
      isRankOneSharpObservable_pauliXPOVM.isSharpObservable,
    coherentInformation_def, coherentInformation_def, hpost₂, Matrix.partialTraceRight_kronecker,
    hM.trace, one_smul, vonNeumannEntropy_kronecker_of_isDensityMatrix hτ hM,
    quantumMutualInformation_def, partialTraceLeft_memPostState₁ hZ.isSharpObservable σ]
  ring

/-- **Equation (35)**: in Example 2, the leakage reduction
`sharpModifiedIPC σ_in pauliZPOVM pauliXPOVM - modifiedIPCMemory σ_{in,M} pauliZPOVM pauliXPOVM`
equals the quantum mutual information `I(A : M)_{σ_{AM}}` of the post-`S_z` bipartite state. -/
theorem leakageDiff_example2State {U_A U_M : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : U_Aᴴ * U_A = 1) (hUM : U_Mᴴ * U_M = 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α' β' : ℝ} (hα0 : 0 ≤ α') (hβ0 : 0 ≤ β') (hsum : α' + β' = 1) :
    sharpModifiedIPC (example2State U_A U_M p α' β').partialTraceRight pauliZPOVM pauliXPOVM -
        modifiedIPCMemory (example2State U_A U_M p α' β') pauliZPOVM pauliXPOVM =
      quantumMutualInformation (memPostState₁ pauliZPOVM (example2State U_A U_M p α' β')) :=
  leakageDiff_eq_quantumMutualInformation_of_pauliZ_pauliX
    (isDensityMatrix_example2State hUA hUM hp0 hp1 hα0 hβ0 hsum)

end Example2General

/-! ### Section IV, Example 2 Special Case: `σ_y` Basis and `Plot.pdf` -/

section Example2PauliY

/-- The Pauli-`y` matrix `σ_y = !![0, -i; i, 0]`. -/
def pauliYMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

theorem pauliYMatrix_def : pauliYMatrix = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by rfl

/-- The unitary matrix whose columns are the normalized eigenvectors of `σ_y`. -/
def pauliYUnit : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; Complex.I, -Complex.I]

theorem pauliYUnit_def :
    pauliYUnit = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![1, 1; Complex.I, -Complex.I] := by rfl

/-- `pauliYUnit` is an isometry (`pauliYUnitᴴ * pauliYUnit = 1`). -/
theorem pauliYUnit_conjTranspose_mul_self : pauliYUnitᴴ * pauliYUnit = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliYUnit_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [inv_pow, sq_sqrt2_complex, Complex.I_sq] <;> norm_num

/-- `pauliYUnit` satisfies `pauliYUnit * pauliYUnitᴴ = 1`. -/
theorem pauliYUnit_mul_conjTranspose_self : pauliYUnit * pauliYUnitᴴ = 1 :=
  mul_conjTranspose_eq_one_of pauliYUnit_conjTranspose_mul_self

/-- `pauliYUnit` diagonalizes `pauliYMatrix` with eigenvalues `1` and `-1`. -/
theorem pauliYUnit_diag_pauliYMatrix :
    pauliYUnit * Matrix.diagonal ![1, -1] * pauliYUnitᴴ = pauliYMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliYUnit_def, pauliYMatrix_def, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] <;> ring_nf <;> simp [inv_pow, sq_sqrt2_complex] <;> ring

/-- The specialized bipartite state `σ_{in,M}(p)` in Example 2 using the `σ_y` eigenbasis and
`α = 1/4`, `β = 3/4`, so `α' = (2p - 1)/(4p)` and `β' = (2p + 1)/(4p)`. -/
def example2YState (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  example2State pauliYUnit pauliYUnit p ((2 * p - 1) / (4 * p)) ((2 * p + 1) / (4 * p))

theorem example2YState_def : example2YState = fun p ↦
    example2State pauliYUnit pauliYUnit p ((2 * p - 1) / (4 * p)) ((2 * p + 1) / (4 * p)) := by
  rfl

@[simp, grind =]
theorem example2YState_apply (p : ℝ) : example2YState p =
    example2State pauliYUnit pauliYUnit p ((2 * p - 1) / (4 * p)) ((2 * p + 1) / (4 * p)) := by
  rfl

private lemma alpha'_nonneg {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    0 ≤ (2 * p - 1) / (4 * p) := div_nonneg (by linarith [hp.1]) (by linarith [hp.1])

private lemma beta'_nonneg {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    0 ≤ (2 * p + 1) / (4 * p) := div_nonneg (by linarith [hp.1]) (by linarith [hp.1])

private lemma alpha'_add_beta' {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    (2 * p - 1) / (4 * p) + (2 * p + 1) / (4 * p) = 1 := by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  field_simp; ring

private lemma example2Y_diag_eq {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    Matrix.diagonal ![(p * ((2 * p - 1) / (4 * p) : ℝ) + (1 - p) / 2 : ℂ),
        (p * ((2 * p + 1) / (4 * p) : ℝ) + (1 - p) / 2 : ℂ)] =
      Matrix.diagonal ![((4⁻¹ : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] := by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.zero_eta,
    Fin.mk_one, Fin.reduceEq]
  · exact_mod_cast (by field_simp; ring : p * ((2 * p - 1) / (4 * p)) + (1 - p) / 2 = 4⁻¹)
  · exact_mod_cast (by field_simp; ring : p * ((2 * p + 1) / (4 * p)) + (1 - p) / 2 = 3 / 4)

/-- For `p ∈ [1/2, 1]`, `example2YState p` is a bipartite density matrix. -/
theorem isDensityMatrix_example2YState {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    (example2YState p).IsDensityMatrix :=
  isDensityMatrix_example2State pauliYUnit_conjTranspose_mul_self
    pauliYUnit_conjTranspose_mul_self (by linarith [hp.1]) hp.2
    (alpha'_nonneg hp) (beta'_nonneg hp) (alpha'_add_beta' hp)

/-- For `p ∈ [1/2, 1]`, the input marginal `Tr_M[example2YState p]` is fixed at
`σ_{in} = pauliYUnit * diagonal ![1/4, 3/4] * pauliYUnitᴴ`. -/
theorem partialTraceRight_example2YState {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    (example2YState p).partialTraceRight =
      pauliYUnit * Matrix.diagonal ![((4⁻¹ : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] * pauliYUnitᴴ := by
  rw [example2YState_apply, partialTraceRight_example2State pauliYUnit_conjTranspose_mul_self
    pauliYUnit_conjTranspose_mul_self p (alpha'_nonneg hp) (beta'_nonneg hp),
    example2Y_diag_eq hp]

/-- For `p ∈ [1/2, 1]`, the memory marginal `Tr_A[example2YState p]` is fixed at
`σ_M = pauliYUnit * diagonal ![1/4, 3/4] * pauliYUnitᴴ`. -/
theorem partialTraceLeft_example2YState {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    (example2YState p).partialTraceLeft =
      pauliYUnit * Matrix.diagonal ![((4⁻¹ : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] * pauliYUnitᴴ := by
  rw [example2YState_apply, partialTraceLeft_example2State pauliYUnit_conjTranspose_mul_self
    pauliYUnit_conjTranspose_mul_self p (alpha'_nonneg hp) (beta'_nonneg hp),
    example2Y_diag_eq hp]

/-- Closed-form leakage difference `I(A : M)_{σ_{AM}}` (in nats) for `example2YState p`. -/
def example2LeakageDiffClosed (p : ℝ) : ℝ :=
  Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) -
    (Real.negMulLog ((1 + p) / 2) + Real.negMulLog ((1 - p) / 2))

theorem example2LeakageDiffClosed_def : example2LeakageDiffClosed = fun p ↦
    Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) -
      (Real.negMulLog ((1 + p) / 2) + Real.negMulLog ((1 - p) / 2)) := by rfl

@[simp, grind =]
theorem example2LeakageDiffClosed_apply (p : ℝ) : example2LeakageDiffClosed p =
    Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) -
      (Real.negMulLog ((1 + p) / 2) + Real.negMulLog ((1 - p) / 2)) := by rfl

/-- Closed-form initial quantum mutual information `I(A : M)_{σ_{in,M}}` (in nats) for
`example2YState p`. -/
def example2InitMutualInfoClosed (p : ℝ) : ℝ :=
  2 * (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)) -
    (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4))

theorem example2InitMutualInfoClosed_def : example2InitMutualInfoClosed = fun p ↦
    2 * (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)) -
      (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4)) := by rfl

@[simp, grind =]
theorem example2InitMutualInfoClosed_apply (p : ℝ) : example2InitMutualInfoClosed p =
    2 * (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)) -
      (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4)) := by rfl

/-- The Hermitian Wootters operator `√ρ (σ_y ⊗ σ_y) ρ* (σ_y ⊗ σ_y) √ρ` whose eigenvalues are the
squares of the singular values of Wootters' spin-flip matrix. -/
def woottersHermitian (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let Y2 := pauliYMatrix ⊗ₖ pauliYMatrix
  cfc Real.sqrt ρ * (Y2 * ρ.map star * Y2) * cfc Real.sqrt ρ

theorem woottersHermitian_def : woottersHermitian = fun ρ ↦
    let Y2 := pauliYMatrix ⊗ₖ pauliYMatrix
    cfc Real.sqrt ρ * (Y2 * ρ.map star * Y2) * cfc Real.sqrt ρ := by rfl

@[simp, grind =]
theorem woottersHermitian_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    woottersHermitian ρ = cfc Real.sqrt ρ *
      ((pauliYMatrix ⊗ₖ pauliYMatrix) * ρ.map star * (pauliYMatrix ⊗ₖ pauliYMatrix)) *
      cfc Real.sqrt ρ := by rfl

private lemma isHermitian_pauliYMatrix : pauliYMatrix.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMatrix_def]

/-- `woottersHermitian ρ` is Hermitian whenever `ρ` is positive semidefinite. -/
theorem isHermitian_woottersHermitian {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (woottersHermitian ρ).IsHermitian := by
  have hY2 : (pauliYMatrix ⊗ₖ pauliYMatrix).IsHermitian := by
    rw [IsHermitian, Matrix.conjTranspose_kronecker, isHermitian_pauliYMatrix.eq]
  have hstar : (ρ.map star).IsHermitian := by
    ext p q; simp only [conjTranspose_apply, Matrix.map_apply, star_star]
    exact (congrFun₂ hρ.isHermitian.eq q p).symm
  rw [woottersHermitian_apply, IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (cfc_realSqrt_isHermitian ρ).eq, hY2.eq,
    hstar.eq]
  simp only [Matrix.mul_assoc]

/-- Wootters concurrence `C(ρ) = max(0, λ₁ - λ₂ - λ₃ - λ₄)` defined from the square roots of the
eigenvalues of `woottersHermitian ρ` (defaulting to `0` if `woottersHermitian ρ` is not
Hermitian). -/
def woottersConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  if hH : (woottersHermitian ρ).IsHermitian then
    let s : Fin 2 × Fin 2 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
    max 0 (2 * Finset.univ.sup' Finset.univ_nonempty s - ∑ i, s i)
  else 0

theorem woottersConcurrence_def : woottersConcurrence = fun ρ ↦
    if hH : (woottersHermitian ρ).IsHermitian then
      let s : Fin 2 × Fin 2 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
      max 0 (2 * Finset.univ.sup' Finset.univ_nonempty s - ∑ i, s i)
    else 0 := by rfl

@[simp, grind =]
theorem woottersConcurrence_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    woottersConcurrence ρ = if hH : (woottersHermitian ρ).IsHermitian then
      let s : Fin 2 × Fin 2 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
      max 0 (2 * Finset.univ.sup' Finset.univ_nonempty s - ∑ i, s i)
    else 0 := by rfl

/-- Closed-form Wootters concurrence `C(σ_{in,M}(p)) = max(0, (√(4p² - 1) - (1 - p))/2)` for
`example2YState p`. -/
def example2ConcurrenceClosed (p : ℝ) : ℝ :=
  max 0 ((Real.sqrt (4 * p ^ 2 - 1) - (1 - p)) / 2)

theorem example2ConcurrenceClosed_def : example2ConcurrenceClosed = fun p ↦
    max 0 ((Real.sqrt (4 * p ^ 2 - 1) - (1 - p)) / 2) := by rfl

@[simp, grind =]
theorem example2ConcurrenceClosed_apply (p : ℝ) : example2ConcurrenceClosed p =
    max 0 ((Real.sqrt (4 * p ^ 2 - 1) - (1 - p)) / 2) := by rfl

/-- Exact entanglement threshold `p_* = (√7 - 1) / 3 ≈ 0.54858` for `example2YState p`. -/
def concurrenceThreshold : ℝ := (Real.sqrt 7 - 1) / 3

theorem concurrenceThreshold_def : concurrenceThreshold = (Real.sqrt 7 - 1) / 3 := by rfl

private lemma vonNeumannEntropy_pauliY_marg : Matrix.vonNeumannEntropy
    (pauliYUnit * Matrix.diagonal ![((4⁻¹ : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] * pauliYUnitᴴ) =
    Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) := by
  rw [Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self pauliYUnit_conjTranspose_mul_self]
  have hdiag : Matrix.diagonal ![((4⁻¹ : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] =
      Matrix.diagonal fun k : Fin 2 ↦ ((if k = 0 then (4⁻¹ : ℝ) else 3 / 4 : ℝ) : ℂ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hdiag, vonNeumannEntropy_diagonal_ofReal, Fin.sum_univ_two]; simp

/-- Exact closed-form evaluation of the leakage difference for `example2YState p` on
`p ∈ [1/2, 1]` (`example2LeakageDiffClosed p`). -/
theorem leakageDiff_example2YState_eq {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    sharpModifiedIPC (example2YState p).partialTraceRight pauliZPOVM pauliXPOVM -
        modifiedIPCMemory (example2YState p) pauliZPOVM pauliXPOVM =
      example2LeakageDiffClosed p := by
  rw [leakageDiff_eq_quantumMutualInformation_of_pauliZ_pauliX
    (isDensityMatrix_example2YState hp)]
  let α' := (2 * p - 1) / (4 * p); let β' := (2 * p + 1) / (4 * p)
  have hsqα : (Real.sqrt α' : ℂ) ^ 2 = (α' : ℂ) := sqrt_sq_complex (alpha'_nonneg hp)
  have hsqβ : (Real.sqrt β' : ℂ) ^ 2 = (β' : ℂ) := sqrt_sq_complex (beta'_nonneg hp)
  have hβ_sub : (β' : ℂ) = 1 - (α' : ℂ) :=
    eq_sub_iff_add_eq'.mpr (by exact_mod_cast alpha'_add_beta' hp)
  let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ if i = 0 then
      !![(Real.sqrt α' : ℂ), -(Real.sqrt β' : ℂ); (Real.sqrt β' : ℂ), (Real.sqrt α' : ℂ)]
    else !![(Real.sqrt α' : ℂ), (Real.sqrt β' : ℂ); -(Real.sqrt β' : ℂ), (Real.sqrt α' : ℂ)]
  have hU (i : Fin 2) : (U i)ᴴ * U i = 1 := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp only [hsqα, hsqβ, hβ_sub] <;> ring
  let D₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(((1 + p) / 2 : ℝ) : ℂ), (((1 - p) / 2 : ℝ) : ℂ)]
  let N (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := (pauliYUnit * U i) * D₂ * (pauliYUnit * U i)ᴴ
  have hB (i : Fin 2) : U i * D₂ * (U i)ᴴ =
      !![(p * α' + (1 - p) / 2 : ℂ),
        (if i = 0 then 1 else -1) * (p * (Real.sqrt α' * Real.sqrt β') : ℂ);
        (if i = 0 then 1 else -1) * (p * (Real.sqrt α' * Real.sqrt β') : ℂ),
        (p * β' + (1 - p) / 2 : ℂ)] := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [U, D₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hsqα, hsqβ, hβ_sub] <;> ring
  have hpost_cq : memPostState₁ pauliZPOVM (example2YState p) = cqState (fun _ ↦ 2⁻¹) N := by
    have heq : example2YState p = example2State pauliYUnit pauliYUnit p α' β' := rfl
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
    have hmem : memPostState₁ pauliZPOVM (example2YState p) (a₁, m₁) (a₂, m₂) =
        if a₁ = a₂ then (example2YState p) (a₁, m₁) (a₁, m₂) else 0 := by
      rw [memPostState₁_apply, luedersChannel_pauliZPOVM_eq]
      fin_cases a₁ <;> fin_cases a₂ <;> simp [pauliZPOVM_apply, Fin.sum_univ_two]
    rw [hmem, cqState_apply, heq]
    by_cases ha : a₁ = a₂
    · subst ha
      have hN_mul : N a₁ = pauliYUnit * (U a₁ * D₂ * (U a₁)ᴴ) * pauliYUnitᴴ := by
        dsimp only [N]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      simp only [↓reduceIte, Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [mul_comm (2⁻¹ : ℂ), hN_mul, hB a₁]
      fin_cases a₁ <;> fin_cases m₁ <;> fin_cases m₂ <;>
        simp [example2State_apply, example2Ket_apply, pauliYUnit_def, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring_nf <;>
        simp [inv_pow, sq_sqrt2_complex, pow_four_sqrt2_complex, Complex.I_sq, hsqα, hsqβ,
          hβ_sub] <;> ring
    · simp [ha]
  have hPU (i : Fin 2) : (pauliYUnit * U i)ᴴ * (pauliYUnit * U i) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pauliYUnitᴴ,
      pauliYUnit_conjTranspose_mul_self, Matrix.one_mul, hU i]
  have hN_herm (i : Fin 2) : (N i).IsHermitian :=
    (isHermitian_conj_iff_of_conjTranspose_mul_self (hPU i)).mpr (by
      ext a b; fin_cases a <;> fin_cases b <;> simp [D₂])
  have hN_tr (i : Fin 2) : (N i).trace = 1 := by
    dsimp only [N]; rw [trace_conj_of_conjTranspose_mul_self (hPU i)]
    simp [D₂, Matrix.trace, Fin.sum_univ_two]; ring
  have hS_N (i : Fin 2) : (N i).vonNeumannEntropy =
      Real.negMulLog ((1 + p) / 2) + Real.negMulLog ((1 - p) / 2) := by
    have hdiag : D₂ = Matrix.diagonal fun k : Fin 2 ↦
        ((if k = 0 then (1 + p) / 2 else (1 - p) / 2 : ℝ) : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [D₂]
    dsimp only [N]; rw [Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self (hPU i), hdiag,
      vonNeumannEntropy_diagonal_ofReal, Fin.sum_univ_two]; simp
  have hsum_N : (∑ i : Fin 2, (2⁻¹ : ℝ) • N i) = (example2YState p).partialTraceLeft := by
    rw [← partialTraceLeft_cqState, ← hpost_cq,
      partialTraceLeft_memPostState₁ isRankOneSharpObservable_pauliZPOVM.isSharpObservable]
  rw [hpost_cq, ← holevoQuantity_eq_quantumMutualInformation _ hN_herm hN_tr,
    holevoQuantity_def, hsum_N, partialTraceLeft_example2YState hp, vonNeumannEntropy_pauliY_marg]
  simp_rw [hS_N, Fin.sum_univ_two]; rw [example2LeakageDiffClosed_apply]; ring

/-- Exact closed-form evaluation of the initial quantum mutual information
`I(A : M)_{σ_{in,M}(p)}` on `p ∈ [1/2, 1]` (`example2InitMutualInfoClosed p`). -/
theorem quantumMutualInformation_example2YState_eq {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    quantumMutualInformation (example2YState p) = example2InitMutualInfoClosed p := by
  let α' := (2 * p - 1) / (4 * p); let β' := (2 * p + 1) / (4 * p)
  have hsqα : (Real.sqrt α' : ℂ) ^ 2 = (α' : ℂ) := sqrt_sq_complex (alpha'_nonneg hp)
  have hsqβ : (Real.sqrt β' : ℂ) ^ 2 = (β' : ℂ) := sqrt_sq_complex (beta'_nonneg hp)
  have hβ_sub : (β' : ℂ) = 1 - (α' : ℂ) :=
    eq_sub_iff_add_eq'.mpr (by exact_mod_cast alpha'_add_beta' hp)
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.sqrt α' : ℂ), -(Real.sqrt β' : ℂ);
    (Real.sqrt β' : ℂ), (Real.sqrt α' : ℂ)]
  let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    bellEvenIso * Q₀ * bellEvenIsoᴴ + bellOddIso * (1 : Matrix (Fin 2) (Fin 2) ℂ) * bellOddIsoᴴ
  have hQ_conj : Qᴴ = bellEvenIso * Q₀ᴴ * bellEvenIsoᴴ +
      bellOddIso * (1 : Matrix (Fin 2) (Fin 2) ℂ) * bellOddIsoᴴ := by
    dsimp only [Q]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hQ : Qᴴ * Q = 1 := by
    have hQ₀ : Q₀ᴴ * Q₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp only [hsqα, hsqβ, hβ_sub] <;> ring
    rw [hQ_conj, bellDecomp_mul, hQ₀]; simp only [Matrix.mul_one, bellIso_sum_proj]
  let d : Fin 2 × Fin 2 → ℝ := fun k ↦ if k = (0, 0) then (1 + 3 * p) / 4 else (1 - p) / 4
  have hR_diag : example2BaseState p α' β' = Q * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Qᴴ := by
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
    let E := bellEvenIso * P₀ * bellEvenIsoᴴ +
      bellOddIso * (0 : Matrix (Fin 2) (Fin 2) ℂ) * bellOddIsoᴴ
    have hd_eq : Matrix.diagonal (fun k ↦ (d k : ℂ)) = p • E + ((1 - p) / 4 : ℝ) • 1 := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
        simp [d, E, P₀, bellEvenIso, bellOddIso, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.real_smul]; ring
    have hdiag0 : Q * E * Qᴴ =
        vecMulVec (example2BaseKet α' β') (star (example2BaseKet α' β')) := by
      rw [hQ_conj, bellDecomp_mul, bellDecomp_mul]; simp only [Matrix.mul_zero, Matrix.zero_mul,
        add_zero]
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
        simp [bellEvenIso, Q₀, P₀, example2BaseKet, vecMulVec_apply, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, conjTranspose_apply, Fin.sum_univ_two]
    rw [hd_eq, Matrix.mul_add, Matrix.add_mul, ← Complex.coe_smul, Matrix.mul_smul,
      Matrix.smul_mul, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_conjTranspose_eq_one_of hQ, Complex.coe_smul, Complex.coe_smul, hdiag0,
      example2BaseState]
  let W := pauliYUnit ⊗ₖ pauliYUnit
  have hWQ : (W * Q)ᴴ * (W * Q) = 1 := by
    have hW : Wᴴ * W = 1 := by
      dsimp only [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pauliYUnit_conjTranspose_mul_self, Matrix.one_kronecker_one]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hQ]
  have hY_conj : example2YState p = (W * Q) * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (W * Q)ᴴ := by
    rw [example2YState_apply, example2State_eq_conj pauliYUnit_conjTranspose_mul_self
      pauliYUnit_conjTranspose_mul_self, hR_diag, Matrix.conjTranspose_mul]
    simp only [W, Matrix.mul_assoc]
  have hS_joint : (example2YState p).vonNeumannEntropy =
      Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4) := by
    rw [hY_conj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWQ,
      vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp [d]; ring
  rw [quantumMutualInformation_def, partialTraceRight_example2YState hp,
    partialTraceLeft_example2YState hp, vonNeumannEntropy_pauliY_marg, hS_joint,
    example2InitMutualInfoClosed_apply]; ring

private lemma pauliYUnit_conj_pauliYMatrix_map_star :
    pauliYUnitᴴ * pauliYMatrix * pauliYUnit.map star = !![(0 : ℂ), 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliYUnit_def, pauliYMatrix_def, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two] <;> ring_nf <;> simp [inv_pow, sq_sqrt2_complex, Complex.I_sq]

private lemma kronecker_map_star {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kroneckerMap_apply]

private lemma map_star_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]

private lemma map_star_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ.map star = (A.map star)ᴴ := by ext i j; simp [conjTranspose_apply]

private def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def pauliJ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  !![(0 : ℂ), 1; -1, 0] ⊗ₖ !![(0 : ℂ), 1; -1, 0]

private lemma pauliJ2_isHermitian : pauliJ2.IsHermitian := by
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
    simp [pauliJ2, kroneckerMap_apply]

private lemma pauliJ2_decomp :
    pauliJ2 = bellEvenIso * pauliX2 * bellEvenIsoᴴ + bellOddIso * (-pauliX2) * bellOddIsoᴴ := by
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
    simp [pauliJ2, pauliX2, kroneckerMap_apply, bellEvenIso, bellOddIso, Matrix.mul_apply,
      conjTranspose_apply, Fin.sum_univ_two]

private lemma woottersHermitian_pauliY_conj
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hR : R.map star = R) :
    let W := pauliYUnit ⊗ₖ pauliYUnit
    woottersHermitian (W * R * Wᴴ) =
      W * (cfc Real.sqrt R * (pauliJ2 * R * pauliJ2) * cfc Real.sqrt R) * Wᴴ := by
  intro W
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      pauliYUnit_conjTranspose_mul_self, Matrix.one_kronecker_one]
  have hWJ : Wᴴ * (pauliYMatrix ⊗ₖ pauliYMatrix) * W.map star = pauliJ2 := by
    dsimp only [W, pauliJ2]; rw [Matrix.conjTranspose_kronecker, kronecker_map_star,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauliYUnit_conj_pauliYMatrix_map_star]
  have hJW : (W.map star)ᴴ * (pauliYMatrix ⊗ₖ pauliYMatrix) * W = pauliJ2 := by
    have hconj := congrArg conjTranspose hWJ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, isHermitian_pauliYMatrix.eq, pauliJ2_isHermitian.eq]
      at hconj
    simpa only [Matrix.mul_assoc] using hconj
  rw [woottersHermitian_apply, Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.sqrt_zero,
    map_star_mul, map_star_mul, hR, map_star_conjTranspose]
  nth_rw 1 [← hWJ]; rw [← hJW]; simp only [Matrix.mul_assoc]

private lemma example2BaseState_map_star (p α' β' : ℝ) :
    (example2BaseState p α' β').map star = example2BaseState p α' β' := by
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
    simp [example2BaseState, example2BaseKet, vecMulVec_apply, Complex.real_smul, map_ofNat]

private lemma example2BaseState_bellDecomp (p : ℝ) {α' β' : ℝ} (hα : 0 ≤ α') (hβ : 0 ≤ β') :
    example2BaseState p α' β' =
      bellEvenIso * !![((p * α' + (1 - p) / 4 : ℝ) : ℂ),
        ((p * (Real.sqrt α' * Real.sqrt β') : ℝ) : ℂ);
        ((p * (Real.sqrt α' * Real.sqrt β') : ℝ) : ℂ),
        ((p * β' + (1 - p) / 4 : ℝ) : ℂ)] * bellEvenIsoᴴ +
      bellOddIso * (((1 - p) / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellOddIsoᴴ := by
  have hcomm := mul_comm (Real.sqrt β' : ℂ) (Real.sqrt α')
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
    simp [example2BaseState, example2BaseKet, vecMulVec_apply, bellEvenIso, bellOddIso,
      Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Complex.real_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hα, Real.mul_self_sqrt hβ, hcomm]

private lemma wootters_bell_charpoly {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hR_psd : R.PosSemidef) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hR_decomp : R = bellEvenIso * B * bellEvenIsoᴴ +
      bellOddIso * (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellOddIsoᴴ) :
    (cfc Real.sqrt R * (pauliJ2 * R * pauliJ2) * cfc Real.sqrt R).charpoly =
      (pauliX2 * B * pauliX2 * B).charpoly *
        (Matrix.diagonal ![((c₀ ^ 2 : ℝ) : ℂ), ((c₀ ^ 2 : ℝ) : ℂ)]).charpoly := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := c₀ • 1
  have hB : B = bellEvenIsoᴴ * R * bellEvenIso := by
    rw [hR_decomp, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc bellEvenIsoᴴ bellEvenIso,
      ← Matrix.mul_assoc bellEvenIsoᴴ bellOddIso, bellEvenIso_conj_mul, bellEven_conj_odd,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have hB_psd := hB ▸ hR_psd.conjTranspose_mul_mul_same bellEvenIso
  have hD_herm : D.IsHermitian := by simp [D, IsHermitian]
  have hRP₁ : R * bellEvenIso = bellEvenIso * B := by
    rw [hR_decomp, Matrix.add_mul, Matrix.mul_assoc (bellEvenIso * B), bellEvenIso_conj_mul,
      Matrix.mul_one, Matrix.mul_assoc (bellOddIso * D), bellOdd_conj_even, Matrix.mul_zero,
      add_zero]
  have hRP₂ : R * bellOddIso = bellOddIso * D := by
    rw [hR_decomp, Matrix.add_mul, Matrix.mul_assoc (bellEvenIso * B), bellEven_conj_odd,
      Matrix.mul_zero, zero_add, Matrix.mul_assoc (bellOddIso * D), bellOddIso_conj_mul,
      Matrix.mul_one]
  let S_B := cfc Real.sqrt B; let S_D := cfc Real.sqrt D
  have hS_R : cfc Real.sqrt R =
      bellEvenIso * S_B * bellEvenIsoᴴ + bellOddIso * S_D * bellOddIsoᴴ := by
    have h1 := hR_psd.isHermitian.cfc_mul_eq_mul_cfc hB_psd.isHermitian hRP₁ Real.sqrt
    have h2 := hR_psd.isHermitian.cfc_mul_eq_mul_cfc hD_herm hRP₂ Real.sqrt
    rw [← Matrix.mul_one (cfc Real.sqrt R), ← bellIso_sum_proj, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc (cfc Real.sqrt R) bellOddIso, h1, h2,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hXD : (-pauliX2) * (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-pauliX2) = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX2, D, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  have hMR : cfc Real.sqrt R * (pauliJ2 * R * pauliJ2) * cfc Real.sqrt R =
      bellEvenIso * (S_B * (pauliX2 * B * pauliX2) * S_B) * bellEvenIsoᴴ +
        bellOddIso * (S_D * D * S_D) * bellOddIsoᴴ := by
    have hJ2 : pauliJ2 * R * pauliJ2 = bellEvenIso * (pauliX2 * B * pauliX2) * bellEvenIsoᴴ +
        bellOddIso * D * bellOddIsoᴴ := by
      rw [pauliJ2_decomp, hR_decomp, bellDecomp_mul, bellDecomp_mul, hXD]
    rw [hS_R, hJ2, bellDecomp_mul, bellDecomp_mul]
  have hSD_sq : S_D * D * S_D =
      Matrix.diagonal ![((c₀ ^ 2 : ℝ) : ℂ), ((c₀ ^ 2 : ℝ) : ℂ)] := by
    have hD_diag : D = Matrix.diagonal fun _ : Fin 2 ↦ (c₀ : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Complex.real_smul]
    dsimp only [S_D]; rw [hD_diag, cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;>
      simp [← Complex.ofReal_mul, mul_right_comm (Real.sqrt c₀) c₀, Real.mul_self_sqrt hc₀, sq]
  rw [hMR, bellDecomp_charpoly, Matrix.mul_assoc S_B, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    cfc_realSqrt_mul_self hB_psd, hSD_sq]

/-- Exact closed-form evaluation of Wootters concurrence `C(example2YState p)` on `p ∈ [1/2, 1]`
(`example2ConcurrenceClosed p`). -/
theorem woottersConcurrence_example2YState_eq {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    woottersConcurrence (example2YState p) = example2ConcurrenceClosed p := by
  have hH := isHermitian_woottersHermitian (isDensityMatrix_example2YState hp).posSemidef
  let α' := (2 * p - 1) / (4 * p); let β' := (2 * p + 1) / (4 * p)
  have hp0 : p ≠ 0 := by linarith [hp.1]
  have hα0 : 0 ≤ α' := alpha'_nonneg hp; have hβ0 : 0 ≤ β' := beta'_nonneg hp
  have h4p2 : 0 ≤ 4 * p ^ 2 - 1 := by nlinarith [hp.1]
  let r : ℝ := Real.sqrt (4 * p ^ 2 - 1)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _; have hr2 : r ^ 2 = 4 * p ^ 2 - 1 := Real.sq_sqrt h4p2
  have hpα : p * α' = (2 * p - 1) / 4 := by dsimp [α']; field_simp
  have hpβ : p * β' = (2 * p + 1) / 4 := by dsimp [β']; field_simp
  have hsqrt_ab : p * (Real.sqrt α' * Real.sqrt β') = r / 4 := by
    have hmul : α' * β' = (4 * p ^ 2 - 1) / (4 * p) ^ 2 := by dsimp [α', β']; field_simp; ring
    rw [← Real.sqrt_mul hα0, hmul, Real.sqrt_div h4p2, Real.sqrt_sq (by linarith [hp.1])]
    dsimp [r]; field_simp
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliYUnit ⊗ₖ pauliYUnit
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := example2BaseState p α' β'
  have hR_psd : R.PosSemidef := ((posSemidef_vecMulVec_self_star _).smul (by linarith [hp.1])).add
    (PosSemidef.one.smul (by linarith [hp.2]))
  have hchar_W : (woottersHermitian (example2YState p)).charpoly =
      (cfc Real.sqrt R * (pauliJ2 * R * pauliJ2) * cfc Real.sqrt R).charpoly := by
    have hW : Wᴴ * W = 1 := by
      dsimp only [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        pauliYUnit_conjTranspose_mul_self, Matrix.one_kronecker_one]
    have hW_conj : woottersHermitian (example2YState p) =
        W * (cfc Real.sqrt R * (pauliJ2 * R * pauliJ2) * cfc Real.sqrt R) * Wᴴ := by
      rw [example2YState_apply, example2State_eq_conj pauliYUnit_conjTranspose_mul_self
        pauliYUnit_conjTranspose_mul_self p α' β']
      exact woottersHermitian_pauliY_conj (example2BaseState_map_star p α' β')
    rw [hW_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  let B : Matrix (Fin 2) (Fin 2) ℂ := (4⁻¹ : ℝ) • !![(p : ℂ), (r : ℂ); (r : ℂ), (p + 2 : ℂ)]
  let c₀ : ℝ := (1 - p) / 4; have hc0 : 0 ≤ c₀ := by dsimp [c₀]; linarith [hp.2]
  have hR_decomp : R = bellEvenIso * B * bellEvenIsoᴴ +
      bellOddIso * (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellOddIsoᴴ := by
    dsimp only [R]; rw [example2BaseState_bellDecomp p hα0 hβ0]; congr 3
    rw [show p * α' + (1 - p) / 4 = 4⁻¹ * p by linarith [hpα],
      show p * (Real.sqrt α' * Real.sqrt β') = 4⁻¹ * r by linarith [hsqrt_ab],
      show p * β' + (1 - p) / 4 = 4⁻¹ * p + 4⁻¹ * 2 by linarith [hpβ]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Complex.real_smul]
  let u : ℝ := Real.sqrt (p * (p + 2)); have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = p * (p + 2) := Real.sq_sqrt (by nlinarith [hp.1])
  let μ₁ : ℝ := ((u + r) / 4) ^ 2; let μ₂ : ℝ := ((u - r) / 4) ^ 2
  have hchar_22 : (pauliX2 * B * pauliX2 * B).charpoly =
      (Matrix.diagonal ![((μ₁ : ℝ) : ℂ), ((μ₂ : ℝ) : ℂ)]).charpoly := by
    have hXBX : pauliX2 * B * pauliX2 =
        (4⁻¹ : ℝ) • !![(p + 2 : ℂ), (r : ℂ); (r : ℂ), (p : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliX2, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have htr : (pauliX2 * B * pauliX2 * B).trace = ((μ₁ : ℝ) : ℂ) + ((μ₂ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add,
        ← (by rw [show μ₁ + μ₂ = (u ^ 2 + r ^ 2) / 8 by dsimp [μ₁, μ₂]; ring, hu2] :
          (p * (p + 2) + r ^ 2) / 8 = μ₁ + μ₂), hXBX]
      simp [B, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]; ring
    have hdet : (pauliX2 * B * pauliX2 * B).det = ((μ₁ : ℝ) : ℂ) * ((μ₂ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        ← (by rw [show μ₁ * μ₂ = ((u ^ 2 - r ^ 2) / 16) ^ 2 by dsimp [μ₁, μ₂]; ring, hu2] :
          ((p * (p + 2) - r ^ 2) / 16) ^ 2 = μ₁ * μ₂),
        Matrix.det_mul, hXBX, Matrix.det_fin_two, Matrix.det_fin_two]
      simp [B, Complex.real_smul]; ring
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
    simp [Matrix.trace, Fin.sum_univ_two]
  let d_mat : Fin 2 × Fin 2 → ℝ := fun k ↦ match k with
    | (0, 0) => μ₁ | (1, 1) => μ₂ | (0, 1) => c₀ ^ 2 | (1, 0) => c₀ ^ 2
  let Δ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal fun k ↦ (d_mat k : ℂ)
  have hchar_total : (woottersHermitian (example2YState p)).charpoly = Δ.charpoly := by
    have hΔ_eq : Δ = bellEvenIso * Matrix.diagonal ![((μ₁ : ℝ) : ℂ), ((μ₂ : ℝ) : ℂ)] *
        bellEvenIsoᴴ + bellOddIso *
          Matrix.diagonal ![((c₀ ^ 2 : ℝ) : ℂ), ((c₀ ^ 2 : ℝ) : ℂ)] * bellOddIsoᴴ := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
        simp [Δ, d_mat, bellEvenIso, bellOddIso, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hchar_W, wootters_bell_charpoly B hR_psd hc0 hR_decomp, hchar_22, hΔ_eq,
      bellDecomp_charpoly]
  have hΔ_herm : Δ.IsHermitian := by rw [IsHermitian, Matrix.diagonal_conjTranspose]; simp [Δ]
  have hmap := hH.map_eigenvalues_of_charpoly_eq_X_pow_mul hΔ_herm
    (by simpa using hchar_total : _ = Polynomial.X ^ 0 * Δ.charpoly)
  simp only [Multiset.replicate_zero, zero_add] at hmap
  have hsqrt_multiset : Finset.univ.val.map (fun i ↦ Real.sqrt (hH.eigenvalues i)) =
      {(u + r) / 4, (u - r) / 4, c₀, c₀} := by
    have hru : r ≤ u := by
      rw [← Real.sqrt_sq hr0, ← Real.sqrt_sq hu0]
      exact Real.sqrt_le_sqrt (by rw [hr2, hu2]; nlinarith [hp.1, hp.2])
    have hms := congrArg (Multiset.map Real.sqrt)
      (hmap.trans (diagonal_eigenvalues_multiset d_mat hΔ_herm))
    rw [Multiset.map_map] at hms
    have hdm : Finset.univ.val.map d_mat = {μ₁, μ₂, c₀ ^ 2, c₀ ^ 2} := by
      rw [show (Finset.univ : Finset (Fin 2 × Fin 2)).val = {(0, 0), (1, 1), (0, 1), (1, 0)}
        by decide]; simp [d_mat]
    change Finset.univ.val.map (Real.sqrt ∘ hH.eigenvalues) = _
    rw [hms, hdm]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith), Real.sqrt_sq hc0]
  let s : Fin 2 × Fin 2 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hc_le : c₀ ≤ (u + r) / 4 := by
    have h1p_le_u : 1 - p ≤ u := by
      rw [← Real.sqrt_sq (by linarith [hp.2] : 0 ≤ 1 - p), ← Real.sqrt_sq hu0]
      exact Real.sqrt_le_sqrt (by rw [hu2]; nlinarith [hp.1])
    dsimp [c₀]; linarith
  have hsup : Finset.univ.sup' Finset.univ_nonempty s = (u + r) / 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · have hi : s i ∈ ({(u + r) / 4, (u - r) / 4, c₀, c₀} : Multiset ℝ) :=
        hsqrt_multiset ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      rcases hi with h | h | h | h <;> linarith
    · obtain ⟨i₀, _, hi₀⟩ :=
        Multiset.mem_map.mp (hsqrt_multiset ▸ by simp : (u + r) / 4 ∈ Finset.univ.val.map s)
      exact hi₀ ▸ Finset.le_sup' s (Finset.mem_univ i₀)
  have hsum_s : ∑ i, s i = (u + r) / 4 + (u - r) / 4 + c₀ + c₀ := by
    rw [show ∑ i, s i = (Finset.univ.val.map s).sum by simp [Finset.sum_map_val], hsqrt_multiset]
    simp [add_assoc]
  rw [woottersConcurrence_apply]; split_ifs
  change max 0 (2 * Finset.univ.sup' Finset.univ_nonempty s - ∑ i, s i) = _
  rw [hsup, hsum_s, example2ConcurrenceClosed_apply]; congr 1; dsimp [c₀, r]; ring

/-- The concurrence threshold `(√7 - 1)/3` is strictly greater than `1/2`. -/
theorem concurrenceThreshold_gt_half : (2⁻¹ : ℝ) < concurrenceThreshold := by
  have hsq : (5 / 2 : ℝ) < Real.sqrt 7 := lt_of_eq_of_lt (Real.sqrt_sq (by norm_num)).symm
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 / 2 : ℝ) ^ 2 < 7))
  rw [concurrenceThreshold_def]; linarith

/-- The concurrence threshold `(√7 - 1)/3` is strictly less than `1`. -/
theorem concurrenceThreshold_lt_one : concurrenceThreshold < 1 := by
  have hsq : Real.sqrt 7 < 4 := lt_of_lt_of_eq
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (7 : ℝ) < 4 ^ 2)) (Real.sqrt_sq (by norm_num))
  rw [concurrenceThreshold_def]; linarith

private lemma example2Concurrence_quad_factor (p : ℝ) :
    3 * p ^ 2 + 2 * p - 2 = 3 * (p - (Real.sqrt 7 - 1) / 3) * (p + (Real.sqrt 7 + 1) / 3) := by
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- On `[1/2, concurrenceThreshold]`, the closed-form Wootters concurrence vanishes identically. -/
theorem example2ConcurrenceClosed_eq_zero_of_le {p : ℝ}
    (hp : p ∈ Set.Icc (2⁻¹ : ℝ) concurrenceThreshold) : example2ConcurrenceClosed p = 0 := by
  rw [example2ConcurrenceClosed_apply, max_eq_left_iff]
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 concurrenceThreshold_lt_one
  have hle0 : p - (Real.sqrt 7 - 1) / 3 ≤ 0 := by
    have := hp.2; rw [concurrenceThreshold_def] at this; linarith
  have hprod := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3) hle0)
    (by have := Real.sqrt_nonneg 7; linarith [hp.1] : 0 ≤ p + (Real.sqrt 7 + 1) / 3)
  have hle : Real.sqrt (4 * p ^ 2 - 1) ≤ 1 - p :=
    (Real.sqrt_le_sqrt (by linarith [example2Concurrence_quad_factor p, hprod])).trans_eq
      (Real.sqrt_sq (by linarith))
  linarith

/-- On `(concurrenceThreshold, 1]`, the closed-form Wootters concurrence is strictly positive. -/
theorem example2ConcurrenceClosed_pos_of_gt {p : ℝ}
    (hp : p ∈ Set.Ioc concurrenceThreshold 1) : 0 < example2ConcurrenceClosed p := by
  rw [example2ConcurrenceClosed_apply, lt_max_iff]; right
  have hgt0 : 0 < p - (Real.sqrt 7 - 1) / 3 := by
    have := hp.1; rw [concurrenceThreshold_def] at this; linarith
  have hprod := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hgt0)
    (by have := Real.sqrt_nonneg 7; linarith : 0 < p + (Real.sqrt 7 + 1) / 3)
  have hsqrt : 1 - p < Real.sqrt (4 * p ^ 2 - 1) :=
    (Real.sqrt_sq (by linarith [hp.2])).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [example2Concurrence_quad_factor p, hprod]))
  linarith

/-- `example2LeakageDiffClosed` is strictly increasing on `[1/2, 1]`. -/
theorem strictMonoOn_example2LeakageDiffClosed :
    StrictMonoOn example2LeakageDiffClosed (Set.Icc (2⁻¹ : ℝ) 1) := by
  have hcont : ContinuousOn example2LeakageDiffClosed (Set.Icc (2⁻¹ : ℝ) 1) := by
    rw [example2LeakageDiffClosed_def]
    exact (continuous_const.sub ((Real.continuous_negMulLog.comp (by fun_prop)).add
      (Real.continuous_negMulLog.comp (by fun_prop)))).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx1 : 0 < (1 + x) / 2 := by linarith [hx.1]
  have hx2 : 0 < (1 - x) / 2 := by linarith [hx.2]
  have hd1 := (Real.hasDerivAt_negMulLog hx1.ne').comp x
    (by simpa using ((hasDerivAt_id x).const_add 1).div_const 2)
  have hd2 := (Real.hasDerivAt_negMulLog hx2.ne').comp x
    (by simpa using ((hasDerivAt_id x).const_sub 1).div_const 2)
  have hd : HasDerivAt example2LeakageDiffClosed
      (2⁻¹ * (Real.log ((1 + x) / 2) - Real.log ((1 - x) / 2))) x := by
    have hsub := (hd1.add hd2).const_sub (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4))
    change HasDerivAt example2LeakageDiffClosed _ x at hsub; convert hsub using 1; ring
  rw [hd.deriv]
  exact mul_pos (by norm_num) (sub_pos.mpr (Real.log_lt_log hx2 (by linarith [hx.1])))

/-- At `p = 1/2`, the leakage difference `example2LeakageDiffClosed (1/2)` vanishes. -/
theorem example2LeakageDiffClosed_half : example2LeakageDiffClosed (2⁻¹ : ℝ) = 0 := by
  rw [example2LeakageDiffClosed_apply, show (1 + (2⁻¹ : ℝ)) / 2 = 3 / 4 by norm_num,
    show (1 - (2⁻¹ : ℝ)) / 2 = 4⁻¹ by norm_num]; ring

/-- For `1/2 < p ≤ 1`, `example2LeakageDiffClosed p > 0` (even on `(1/2, p_*]` where concurrence
vanishes). -/
theorem example2LeakageDiffClosed_pos_of_gt {p : ℝ} (hp0 : (2⁻¹ : ℝ) < p) (hp1 : p ≤ 1) :
    0 < example2LeakageDiffClosed p := by
  rw [← example2LeakageDiffClosed_half]
  exact strictMonoOn_example2LeakageDiffClosed ⟨le_refl _, by norm_num⟩ ⟨hp0.le, hp1⟩ hp0

/-- At `p = 1`, `example2LeakageDiffClosed 1 = Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)`. -/
theorem example2LeakageDiffClosed_one :
    example2LeakageDiffClosed 1 = Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) := by
  rw [example2LeakageDiffClosed_apply]; norm_num [Real.negMulLog_one, Real.negMulLog_zero]

/-- `example2InitMutualInfoClosed` is strictly increasing on `[1/2, 1]`. -/
theorem strictMonoOn_example2InitMutualInfoClosed :
    StrictMonoOn example2InitMutualInfoClosed (Set.Icc (2⁻¹ : ℝ) 1) := by
  have hcont : ContinuousOn example2InitMutualInfoClosed (Set.Icc (2⁻¹ : ℝ) 1) := by
    rw [example2InitMutualInfoClosed_def]
    exact (continuous_const.sub ((Real.continuous_negMulLog.comp (by fun_prop)).add
      (continuous_const.mul (Real.continuous_negMulLog.comp (by fun_prop))))).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx1 : 0 < (1 + 3 * x) / 4 := by linarith [hx.1]
  have hx2 : 0 < (1 - x) / 4 := by linarith [hx.2]
  have hd1 := (Real.hasDerivAt_negMulLog hx1.ne').comp x (by
    simpa using (((hasDerivAt_id x).const_mul (3 : ℝ)).const_add 1).div_const 4)
  have hd2 := ((Real.hasDerivAt_negMulLog hx2.ne').comp x (by
    simpa using ((hasDerivAt_id x).const_sub 1).div_const 4)).const_mul (3 : ℝ)
  have hd : HasDerivAt example2InitMutualInfoClosed
      ((3 / 4 : ℝ) * (Real.log ((1 + 3 * x) / 4) - Real.log ((1 - x) / 4))) x := by
    have hsub := (hd1.add hd2).const_sub (2 * (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)))
    change HasDerivAt example2InitMutualInfoClosed _ x at hsub; convert hsub using 1; ring
  rw [hd.deriv]
  exact mul_pos (by norm_num) (sub_pos.mpr (Real.log_lt_log hx2 (by linarith [hx.1])))

/-- For all `p ∈ [1/2, 1]`, the initial mutual information `example2InitMutualInfoClosed p` is
strictly positive (even at `p = 1/2`, where `256 * 3125 > 531441`). -/
theorem example2InitMutualInfoClosed_pos {p : ℝ} (hp : p ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    0 < example2InitMutualInfoClosed p := by
  have hhalf : 0 < example2InitMutualInfoClosed (2⁻¹ : ℝ) := by
    rw [example2InitMutualInfoClosed_apply, show (1 + 3 * (2⁻¹ : ℝ)) / 4 = 5 / 8 by norm_num,
      show (1 - (2⁻¹ : ℝ)) / 4 = 1 / 8 by norm_num, show (4⁻¹ : ℝ) = 1 / 4 by norm_num,
      negMulLog_div (by norm_num) (by norm_num), negMulLog_div (by norm_num) (by norm_num),
      negMulLog_div (by norm_num) (by norm_num), negMulLog_div (by norm_num) (by norm_num),
      Real.log_one, show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
      show Real.log (8 : ℝ) = 3 * Real.log 2 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num]
    have hdiff := sub_pos.mpr (Real.log_lt_log (by norm_num : (0 : ℝ) < 531441)
      (by norm_num : (531441 : ℝ) < 256 * 3125))
    rw [show (256 * 3125 : ℝ) = 2 ^ 8 * 5 ^ 5 by norm_num, show (531441 : ℝ) = 3 ^ 12 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at hdiff
    norm_num at hdiff; linarith
  rcases eq_or_lt_of_le hp.1 with rfl | hlt
  · exact hhalf
  · exact hhalf.trans (strictMonoOn_example2InitMutualInfoClosed ⟨le_refl _, by norm_num⟩ hp hlt)

/-- At `p = 1`, `example2InitMutualInfoClosed 1 = 2 * (Real.negMulLog (4⁻¹) +
Real.negMulLog (3 / 4))`. -/
theorem example2InitMutualInfoClosed_one :
    example2InitMutualInfoClosed 1 = 2 * (Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4)) := by
  rw [example2InitMutualInfoClosed_apply]; norm_num [Real.negMulLog_one, Real.negMulLog_zero]

/-- `example2ConcurrenceClosed` is monotone nondecreasing on `[1/2, 1]`. -/
theorem monotoneOn_example2ConcurrenceClosed :
    MonotoneOn example2ConcurrenceClosed (Set.Icc (2⁻¹ : ℝ) 1) := fun p₁ hp₁ p₂ hp₂ hle ↦ by
  rw [example2ConcurrenceClosed_apply, example2ConcurrenceClosed_apply]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (Real.sqrt_le_sqrt (by nlinarith [hp₁.1, hp₂.1])) (by linarith)) (by norm_num))

/-- `example2ConcurrenceClosed` is strictly increasing on `[concurrenceThreshold, 1]`. -/
theorem strictMonoOn_example2ConcurrenceClosed_threshold :
    StrictMonoOn example2ConcurrenceClosed (Set.Icc concurrenceThreshold 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hgt {q : ℝ} (hq : q ∈ Set.Ioc concurrenceThreshold 1) :
      0 ≤ (Real.sqrt (4 * q ^ 2 - 1) - (1 - q)) / 2 := by
    have hpos := example2ConcurrenceClosed_pos_of_gt hq
    rw [example2ConcurrenceClosed_apply, lt_max_iff] at hpos
    exact hpos.elim (fun h ↦ absurd h (lt_irrefl 0)) le_of_lt
  have h1 : 0 ≤ (Real.sqrt (4 * p₁ ^ 2 - 1) - (1 - p₁)) / 2 := by
    rcases eq_or_lt_of_le hp₁.1 with rfl | hlt1
    · have hq0 : 3 * concurrenceThreshold ^ 2 + 2 * concurrenceThreshold - 2 = 0 := by
        rw [example2Concurrence_quad_factor, concurrenceThreshold_def]; ring_nf
      have hsq : Real.sqrt (4 * concurrenceThreshold ^ 2 - 1) = 1 - concurrenceThreshold :=
        (congrArg Real.sqrt (by linarith [hq0] :
          4 * concurrenceThreshold ^ 2 - 1 = (1 - concurrenceThreshold) ^ 2)).trans
          (Real.sqrt_sq (by linarith [concurrenceThreshold_lt_one]))
      linarith
    · exact hgt ⟨hlt1, hp₁.2⟩
  rw [example2ConcurrenceClosed_apply, example2ConcurrenceClosed_apply, max_eq_right h1,
    max_eq_right (hgt ⟨lt_of_le_of_lt hp₁.1 hlt, hp₂.2⟩)]
  have hp1_gt : (2⁻¹ : ℝ) < p₁ := lt_of_lt_of_le concurrenceThreshold_gt_half hp₁.1
  have hsq := Real.sqrt_lt_sqrt (by nlinarith [hp1_gt] : 0 ≤ 4 * p₁ ^ 2 - 1)
    (by nlinarith [hp1_gt, hlt] : 4 * p₁ ^ 2 - 1 < 4 * p₂ ^ 2 - 1)
  linarith

/-- **Erratum #4 (`arXiv:2102.07732v3`, Fig. 1 / `Plot.pdf` caption)**: although the caption
claims all three plotted curves are normalized by their maximum values, at `p = 1` the plotted
quantities in bits equal `I(A:M)/log 2 > 1`, `C(1) < 1`, and `(I - I^M)/log 2 < 1`. -/
theorem plot_not_normalized :
    example2InitMutualInfoClosed 1 / Real.log 2 > 1 ∧ example2ConcurrenceClosed 1 < 1 ∧
      example2LeakageDiffClosed 1 / Real.log 2 < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : Real.negMulLog (4⁻¹) + Real.negMulLog (3 / 4) =
      2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [show (4⁻¹ : ℝ) = 1 / 4 by norm_num, negMulLog_div (by norm_num) (by norm_num),
      negMulLog_div (by norm_num) (by norm_num), Real.log_one, show Real.log (4 : ℝ) =
        2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [gt_iff_lt, one_lt_div hlog2, example2InitMutualInfoClosed_one, hS]
    have h43 := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h43; norm_num at h43; linarith
  · rw [example2ConcurrenceClosed_apply]
    have hsq3 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num)); norm_num; linarith
  · rw [div_lt_one hlog2, example2LeakageDiffClosed_one, hS]
    have h16 := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 27)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow] at h16; norm_num at h16; linarith

/-- **Erratum #5 (`arXiv:2102.07732v3`, Sec. IV Example 2 text)**: the paper claims the
leakage difference is a monotonically increasing function of concurrence, whereas concurrence is
identically `0` on `[1/2, p_*]` while the leakage difference strictly increases from `0` to
`example2LeakageDiffClosed p_* > 0`. -/
theorem leakageDiff_not_function_of_concurrence :
    ¬ ∃ f : ℝ → ℝ, ∀ p ∈ Set.Icc (2⁻¹ : ℝ) 1,
      example2LeakageDiffClosed p = f (example2ConcurrenceClosed p) := by
  rintro ⟨f, hf⟩
  have h1 := hf (2⁻¹ : ℝ) ⟨le_refl _, by norm_num⟩
  have h2 := hf concurrenceThreshold
    ⟨concurrenceThreshold_gt_half.le, concurrenceThreshold_lt_one.le⟩
  have hc1 := example2ConcurrenceClosed_eq_zero_of_le ⟨le_refl _, concurrenceThreshold_gt_half.le⟩
  have hc2 := example2ConcurrenceClosed_eq_zero_of_le ⟨concurrenceThreshold_gt_half.le, le_refl _⟩
  have hl2 := example2LeakageDiffClosed_pos_of_gt concurrenceThreshold_gt_half
    concurrenceThreshold_lt_one.le
  rw [hc1, example2LeakageDiffClosed_half] at h1; rw [hc2, ← h1] at h2; linarith

end Example2PauliY

/-! ### Section IV: Conjecture 1 Disproof and Valid Family Monotonicity -/

section Conjecture1

/-- **Conjecture 1** (`arXiv:2102.07732v3`, Sec. IV): across arbitrary bipartite states `σ₁`, `σ₂`
with the same input marginal `Tr_M[σ₁] = Tr_M[σ₂]` and rank-one sharp measurements `X, Y`,
increasing initial quantum mutual information `I(A : M)_{σ₁} ≤ I(A : M)_{σ₂}` is claimed to
monotonically decrease the memory-assisted modified IPC `modifiedIPCMemory`. -/
def MemoryCorrelationLeakageConjecture.{u₁, u₂, u₃, u₄} : Prop :=
  ∀ (n : Type u₁) (n_M : Type u₂) (Ω₁ : Type u₃) (Ω₂ : Type u₄)
    [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
    [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
    (σ₁ σ₂ : Matrix (n × n_M) (n × n_M) ℂ),
    σ₁.IsDensityMatrix → σ₂.IsDensityMatrix → σ₁.partialTraceRight = σ₂.partialTraceRight →
    ∀ (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ),
      IsRankOneSharpObservable X → IsRankOneSharpObservable Y →
      quantumMutualInformation σ₁ ≤ quantumMutualInformation σ₂ →
      modifiedIPCMemory σ₂ X Y ≤ modifiedIPCMemory σ₁ X Y

theorem MemoryCorrelationLeakageConjecture_def.{u₁, u₂, u₃, u₄} :
    MemoryCorrelationLeakageConjecture.{u₁, u₂, u₃, u₄} =
    (∀ (n : Type u₁) (n_M : Type u₂) (Ω₁ : Type u₃) (Ω₂ : Type u₄)
      [Fintype n] [DecidableEq n] [Fintype n_M] [DecidableEq n_M]
      [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
      (σ₁ σ₂ : Matrix (n × n_M) (n × n_M) ℂ),
      σ₁.IsDensityMatrix → σ₂.IsDensityMatrix → σ₁.partialTraceRight = σ₂.partialTraceRight →
      ∀ (X : Ω₁ → Matrix n n ℂ) (Y : Ω₂ → Matrix n n ℂ),
        IsRankOneSharpObservable X → IsRankOneSharpObservable Y →
        quantumMutualInformation σ₁ ≤ quantumMutualInformation σ₂ →
        modifiedIPCMemory σ₂ X Y ≤ modifiedIPCMemory σ₁ X Y) := by rfl

private lemma lift_isRankOneSharpObservable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω]
    (e₁ : n ≃ Fin 2) (eΩ : Ω ≃ Fin 2) {A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsRankOneSharpObservable A) :
    IsRankOneSharpObservable (fun x ↦ (A (eΩ x)).submatrix e₁ e₁) := by
  rw [isRankOneSharpObservable_iff, isSharpObservable_iff, isPOVM_iff]
  refine ⟨⟨⟨fun x ↦ (hA.isSharpObservable.isPOVM.posSemidef _).submatrix e₁, ?_⟩, fun x ↦ ?_⟩,
    fun x ↦ ?_⟩
  · ext a b; simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp eΩ (fun y ↦ A y (e₁ a) (e₁ b)), ← Matrix.sum_apply,
      hA.isSharpObservable.isPOVM.sum_eq_one, Matrix.one_apply, Matrix.one_apply]
    simp [e₁.injective.eq_iff]
  · ext a b; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e₁ (fun k ↦ A (eΩ x) (e₁ a) k * A (eΩ x) k (e₁ b)),
      ← Matrix.mul_apply, hA.isSharpObservable.mul_self]
  · obtain ⟨v, hv1, hvA⟩ := (isRankOneSharpObservable_iff.mp hA).2 (eΩ x)
    exact ⟨v ∘ e₁, (Equiv.sum_comp e₁ (fun i ↦ star (v i) * v i)).trans hv1,
      by ext a b; simp [hvA, vecMulVec]⟩

private lemma lift_luedersChannel {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω]
    (e₁ : n ≃ Fin 2) (eΩ : Ω ≃ Fin 2) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    luedersChannel (fun x ↦ (A (eΩ x)).submatrix e₁ e₁) (M.submatrix e₁ e₁) =
      (luedersChannel A M).submatrix e₁ e₁ := by
  ext a b; simp only [luedersChannel_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv eΩ _ _ fun c ↦ Fintype.sum_equiv e₁ _ _ fun j ↦ ?_
  exact congrArg (· * _) (Fintype.sum_equiv e₁ _ _ fun k ↦ rfl)

/-- **Disproof of Conjecture 1**: with fixed input marginal `τ = (1/2) I`, `X = pauliZPOVM`, and
`Y = pauliXPOVM`, the `X`-`Z` classically correlated state
`σ₂ = (1/2)(|+⟩⟨+| ⊗ |0⟩⟨0| + |-⟩⟨-| ⊗ |1⟩⟨1|)` has strictly larger initial mutual information
than the `Z`-`Z` Werner-diagonal state `σ₁ = (3/4)((1/2)(|00⟩⟨00| + |11⟩⟨11|)) + (1/4)(τ ⊗ τ)`,
yet `modifiedIPCMemory σ₂ X Y = log 2 > H₂(7/8) = modifiedIPCMemory σ₁ X Y`. -/
theorem not_memoryCorrelationLeakageConjecture.{u₁, u₂, u₃, u₄} :
    ¬ MemoryCorrelationLeakageConjecture.{u₁, u₂, u₃, u₄} := by
  intro hconj
  let τ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hτ_eq : τ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [τ]
  have hτ : τ.IsDensityMatrix := hτ_eq ▸ Matrix.isDensityMatrix_inv_card_smul_one
  have hSτ : τ.vonNeumannEntropy = Real.log 2 := by
    rw [hτ_eq, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]; norm_num
  have hZ := isRankOneSharpObservable_pauliZPOVM; have hX := isRankOneSharpObservable_pauliXPOVM
  have hsumZ : pauliZPOVM 0 + pauliZPOVM 1 = 1 := by
    simpa [Fin.sum_univ_two] using hZ.isSharpObservable.isPOVM.sum_eq_one
  have hsumX : pauliXPOVM 0 + pauliXPOVM 1 = 1 := by
    simpa [Fin.sum_univ_two] using hX.isSharpObservable.isPOVM.sum_eq_one
  let σ₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (3 / 4 : ℝ) • ((2⁻¹ : ℝ) • (pauliZPOVM 0 ⊗ₖ pauliZPOVM 0 + pauliZPOVM 1 ⊗ₖ pauliZPOVM 1)) +
      (4⁻¹ : ℝ) • (τ ⊗ₖ τ)
  let σ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (2⁻¹ : ℝ) • (pauliXPOVM 0 ⊗ₖ pauliZPOVM 0 + pauliXPOVM 1 ⊗ₖ pauliZPOVM 1)
  have hσ₁_diag : σ₁ = Matrix.diagonal (fun k : Fin 2 × Fin 2 ↦
      ((if k.1 = k.2 then (7 / 16 : ℝ) else 1 / 16 : ℝ) : ℂ)) := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
      simp [σ₁, τ, pauliZPOVM_apply, kroneckerMap_apply, Complex.real_smul] <;> norm_num
  let hZ_psd := hZ.isSharpObservable.isPOVM.posSemidef
  have hσ₁ : σ₁.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨(((((hZ_psd 0).kronecker (hZ_psd 0)).add
        ((hZ_psd 1).kronecker (hZ_psd 1))).smul (by norm_num)).smul (by norm_num)).add
        ((hτ.posSemidef.kronecker hτ.posSemidef).smul (by norm_num)), ?_⟩
    rw [hσ₁_diag, Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hσ₂ : σ₂.IsDensityMatrix := by
    let hX_psd := hX.isSharpObservable.isPOVM.posSemidef
    refine Matrix.isDensityMatrix_iff.mpr ⟨(((hX_psd 0).kronecker (hZ_psd 0)).add
      ((hX_psd 1).kronecker (hZ_psd 1))).smul (by norm_num), ?_⟩
    simp only [σ₂, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
      hX.trace_eq_one, hZ.trace_eq_one, mul_one, Complex.real_smul]; norm_num
  have hσ₁_ptrR : σ₁.partialTraceRight = τ := by
    rw [hσ₁_diag]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.partialTraceRight_apply, τ, Fin.sum_univ_two, Complex.real_smul] <;> norm_num
  have hσ₁_ptrL : σ₁.partialTraceLeft = τ := by
    rw [hσ₁_diag]; ext m₁ m₂; fin_cases m₁ <;> fin_cases m₂ <;>
      simp [Matrix.partialTraceLeft_apply, τ, Fin.sum_univ_two, Complex.real_smul] <;> norm_num
  have hσ₂_ptrR : σ₂.partialTraceRight = τ := by
    simp only [σ₂, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add,
      Matrix.partialTraceRight_kronecker, hZ.trace_eq_one, one_smul, hsumX, τ]
  have hσ₂_ptrL : σ₂.partialTraceLeft = τ := by
    simp only [σ₂, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add,
      Matrix.partialTraceLeft_kronecker, hX.trace_eq_one, one_smul, hsumZ, τ]
  have hS_σ₂ : σ₂.vonNeumannEntropy = Real.log 2 := by
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    have hc2 : c * c = (2⁻¹ : ℂ) := by rw [← sq, inv_pow, sq_sqrt2_complex]
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
    have hH : Hᴴ * H = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, c, Matrix.mul_apply, Fin.sum_univ_two, hc2] <;> norm_num
    have hH_pauliZ (x : Fin 2) : H * pauliZPOVM x * Hᴴ = pauliXPOVM x := by
      fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [H, c, pauliZPOVM_apply, pauliXPOVM_apply, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two, hc2]
    let D_zz := (2⁻¹ : ℝ) • (pauliZPOVM 0 ⊗ₖ pauliZPOVM 0 + pauliZPOVM 1 ⊗ₖ pauliZPOVM 1)
    let HI := H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hconj_eq : HI * D_zz * HIᴴ = σ₂ := by
      simp only [HI, D_zz, σ₂, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hH_pauliZ]
    have hHI : HIᴴ * HI = 1 := by
      dsimp only [HI]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hH, Matrix.mul_one, Matrix.one_kronecker_one]
    have hD_zz_diag : D_zz = Matrix.diagonal (fun k : Fin 2 × Fin 2 ↦
        ((if k.1 = k.2 then (2⁻¹ : ℝ) else 0 : ℝ) : ℂ)) := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
        simp [D_zz, pauliZPOVM_apply, kroneckerMap_apply, Complex.real_smul]
    rw [← hconj_eq, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hHI, hD_zz_diag,
      vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.negMulLog_def, Real.log_inv]; ring
  have hI_σ₂ : quantumMutualInformation σ₂ = Real.log 2 := by
    rw [quantumMutualInformation_def, hσ₂_ptrR, hσ₂_ptrL, hSτ, hS_σ₂]; ring
  have hH_val : Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8) =
      3 * Real.log 2 - (7 / 8 : ℝ) * Real.log 7 := by
    rw [negMulLog_div (by norm_num) (by norm_num), negMulLog_div (by norm_num) (by norm_num),
      Real.log_one, show Real.log (8 : ℝ) = 3 * Real.log 2 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num]; ring
  have hS_σ₁ : σ₁.vonNeumannEntropy =
      Real.log 2 + (Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8)) := by
    rw [hσ₁_diag, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.sum_univ_two]
    rw [negMulLog_div (by norm_num) (by norm_num), negMulLog_div (by norm_num) (by norm_num),
      Real.log_one, show Real.log (16 : ℝ) = 4 * Real.log 2 by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num, hH_val]; ring
  have hI_σ₁ : quantumMutualInformation σ₁ =
      Real.log 2 - (Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8)) := by
    rw [quantumMutualInformation_def, hσ₁_ptrR, hσ₁_ptrL, hSτ, hS_σ₁]; ring
  have hH_pos : 0 < Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8) := by
    have hp := Real.log_lt_log (by norm_num) (by norm_num : (7 ^ 7 : ℝ) < 2 ^ 24)
    rw [Real.log_pow, Real.log_pow] at hp; norm_num at hp; linarith
  have hpost₁_σ₁ : memPostState₁ pauliZPOVM σ₁ = σ₁ := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; rw [memPostState₁_apply, luedersChannel_pauliZPOVM_eq, hσ₁_diag]
    fin_cases a₁ <;> fin_cases m₁ <;> fin_cases a₂ <;> fin_cases m₂ <;>
      simp [pauliZPOVM_apply, Fin.sum_univ_two]
  have hpost₁_σ₂ : memPostState₁ pauliZPOVM σ₂ = τ ⊗ₖ τ := by
    rw [memPostState₁_def]; dsimp only [σ₂]
    rw [← Complex.coe_smul, map_smul, map_add, tensorIdRight_kronecker, tensorIdRight_kronecker,
      Complex.coe_smul, luedersChannel_pauliZPOVM_pauliXPOVM 0,
      luedersChannel_pauliZPOVM_pauliXPOVM 1]
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; have he := congrFun₂ hsumZ m₁ m₂
    simp only [Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply, τ, Complex.real_smul,
      Matrix.one_apply] at he ⊢; rw [← mul_add, he]; ring
  have hsharp_τ := sharpModifiedIPC_inv_card_smul_one_pauliZ_pauliX
  have hleak₁ : modifiedIPCMemory σ₁ pauliZPOVM pauliXPOVM =
      Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8) := by
    have hd := leakageDiff_eq_quantumMutualInformation_of_pauliZ_pauliX hσ₁
    rw [hσ₁_ptrR, hsharp_τ, hpost₁_σ₁, hI_σ₁] at hd; linarith
  have hleak₂ : modifiedIPCMemory σ₂ pauliZPOVM pauliXPOVM = Real.log 2 := by
    have hd := leakageDiff_eq_quantumMutualInformation_of_pauliZ_pauliX hσ₂
    rw [hσ₂_ptrR, hsharp_τ, hpost₁_σ₂,
      quantumMutualInformation_kronecker_of_isDensityMatrix hτ hτ] at hd; linarith
  have hH_lt_log2 : Real.negMulLog (7 / 8) + Real.negMulLog (1 / 8) < Real.log 2 := by
    have hpow := Real.log_lt_log (by norm_num) (by norm_num : (2 ^ 16 : ℝ) < 7 ^ 7)
    rw [Real.log_pow, Real.log_pow] at hpow; norm_num at hpow; linarith
  let e₁ : ULift.{u₁} (Fin 2) ≃ Fin 2 := Equiv.ulift
  let e₂ : ULift.{u₂} (Fin 2) ≃ Fin 2 := Equiv.ulift
  let e₃ : ULift.{u₃} (Fin 2) ≃ Fin 2 := Equiv.ulift
  let e₄ : ULift.{u₄} (Fin 2) ≃ Fin 2 := Equiv.ulift
  let e₁₂ := e₁.prodCongr e₂
  have hptrR (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (σ.submatrix e₁₂ e₁₂).partialTraceRight = σ.partialTraceRight.submatrix e₁ e₁ := by
    ext a b; simpa [Matrix.partialTraceRight_apply, e₁₂] using
      Equiv.sum_comp e₂ (fun m ↦ σ (e₁ a, m) (e₁ b, m))
  have hptrL (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (σ.submatrix e₁₂ e₁₂).partialTraceLeft = σ.partialTraceLeft.submatrix e₂ e₂ := by
    ext m₁ m₂; simpa [Matrix.partialTraceLeft_apply, e₁₂] using
      Equiv.sum_comp e₁ (fun a ↦ σ (a, e₂ m₁) (a, e₂ m₂))
  let Z' := fun x ↦ (pauliZPOVM (e₃ x)).submatrix e₁ e₁
  let X' := fun y ↦ (pauliXPOVM (e₄ y)).submatrix e₁ e₁
  have hZ' : IsRankOneSharpObservable Z' := lift_isRankOneSharpObservable e₁ e₃ hZ
  have hX' : IsRankOneSharpObservable X' := lift_isRankOneSharpObservable e₁ e₄ hX
  have hleak_lift (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : σ.IsDensityMatrix) :
      modifiedIPCMemory (σ.submatrix e₁₂ e₁₂) Z' X' =
        modifiedIPCMemory σ pauliZPOVM pauliXPOVM := by
    rw [modifiedIPCMemory_eq ((Matrix.isDensityMatrix_submatrix_equiv e₁₂).mpr hσ) hZ'
      hX'.isSharpObservable, modifiedIPCMemory_eq hσ hZ hX.isSharpObservable]
    have hm1 : memPostState₁ Z' (σ.submatrix e₁₂ e₁₂) =
        (memPostState₁ pauliZPOVM σ).submatrix e₁₂ e₁₂ := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; rw [memPostState₁_apply, Matrix.submatrix_apply, memPostState₁_apply]
      exact congrFun₂ (lift_luedersChannel e₁ e₃ pauliZPOVM
        (Matrix.of fun i j ↦ σ (i, e₂ m₁) (j, e₂ m₂))) a₁ a₂
    have hm2 : memPostState₂ Z' X' (σ.submatrix e₁₂ e₁₂) =
        (memPostState₂ pauliZPOVM pauliXPOVM σ).submatrix e₁₂ e₁₂ := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩; rw [memPostState₂_apply, hm1, Matrix.submatrix_apply,
        memPostState₂_apply]
      exact congrFun₂ (lift_luedersChannel e₁ e₄ pauliXPOVM
        (Matrix.of fun i j ↦ memPostState₁ pauliZPOVM σ (i, e₂ m₁) (j, e₂ m₂))) a₁ a₂
    rw [hm1, hm2, Matrix.vonNeumannEntropy_submatrix_equiv,
      Matrix.vonNeumannEntropy_submatrix_equiv]; congr 1
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp e₃ (fun y ↦
      memCondProb pauliZPOVM σ y * (luedersChannel pauliXPOVM (pauliZPOVM y)).vonNeumannEntropy))
    rw [memCondProb_eq hZ'.isSharpObservable, memCondProb_eq hZ.isSharpObservable, hptrR,
      lift_luedersChannel e₁ e₄ pauliXPOVM (pauliZPOVM (e₃ x)),
      Matrix.vonNeumannEntropy_submatrix_equiv]
    refine congrArg (· * _) (congrArg Complex.re ?_)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Z', Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₁ _ _ fun i ↦ Fintype.sum_equiv e₁ _ _ fun j ↦ rfl
  rw [MemoryCorrelationLeakageConjecture_def] at hconj
  have hI_eq (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      quantumMutualInformation (σ.submatrix e₁₂ e₁₂) = quantumMutualInformation σ := by
    simp only [quantumMutualInformation_def, hptrR, hptrL,
      Matrix.vonNeumannEntropy_submatrix_equiv]
  have hcontra := hconj (ULift.{u₁} (Fin 2)) (ULift.{u₂} (Fin 2)) (ULift.{u₃} (Fin 2))
    (ULift.{u₄} (Fin 2)) (σ₁.submatrix e₁₂ e₁₂) (σ₂.submatrix e₁₂ e₁₂)
    ((Matrix.isDensityMatrix_submatrix_equiv e₁₂).mpr hσ₁)
    ((Matrix.isDensityMatrix_submatrix_equiv e₁₂).mpr hσ₂)
    (by rw [hptrR, hptrR, hσ₁_ptrR, hσ₂_ptrR])
    Z' X' hZ' hX' (by rw [hI_eq, hI_eq, hI_σ₁, hI_σ₂]; linarith)
  rw [hleak_lift σ₁ hσ₁, hleak_lift σ₂ hσ₂, hleak₁, hleak₂] at hcontra; linarith

/-- **Valid family-restricted monotonicity for Example 2**: along the marginal-preserving `σ_y`
family `example2YState p` (`p ∈ [1/2, 1]`), initial mutual information is strictly increasing in
`p` (`I(example2YState p₁) ≤ I(example2YState p₂) ↔ p₁ ≤ p₂`) and memory-assisted modified IPC is
antitone in `p`. -/
theorem example2_leakage_antitone_in_mutualInfo {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (2⁻¹ : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (2⁻¹ : ℝ) 1) :
    (quantumMutualInformation (example2YState p₁) ≤
        quantumMutualInformation (example2YState p₂) ↔ p₁ ≤ p₂) ∧
      (p₁ ≤ p₂ →
        modifiedIPCMemory (example2YState p₂) pauliZPOVM pauliXPOVM ≤
          modifiedIPCMemory (example2YState p₁) pauliZPOVM pauliXPOVM) := by
  refine ⟨?_, fun hle ↦ ?_⟩
  · rw [quantumMutualInformation_example2YState_eq hp₁,
      quantumMutualInformation_example2YState_eq hp₂]
    exact strictMonoOn_example2InitMutualInfoClosed.le_iff_le hp₁ hp₂
  · have hptr : (example2YState p₁).partialTraceRight = (example2YState p₂).partialTraceRight := by
      rw [partialTraceRight_example2YState hp₁, partialTraceRight_example2YState hp₂]
    have hdiff2 := leakageDiff_example2YState_eq hp₂; rw [← hptr] at hdiff2
    linarith [leakageDiff_example2YState_eq hp₁,
      strictMonoOn_example2LeakageDiffClosed.monotoneOn hp₁ hp₂ hle]

end Conjecture1

end Papers.arxiv_2102_07732
