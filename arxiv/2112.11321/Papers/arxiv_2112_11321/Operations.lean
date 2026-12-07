module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import TauCeti.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum States, Fidelity, Support Projections, and Resource Sets (`arXiv:2112.11321v4`)

Formalization of quantum states, pure states, Uhlmann fidelity, support projections, Douglas's
range-inclusion lemma, and general/convex/affine resource sets from Bartosz Regula,
*"Tight constraints on probabilistic convertibility of quantum states"* (`arXiv:2112.11321v4`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_11321`:

- **Density-matrix order and compactness**:
  `isDensityMatrix_le_one`, `posSemidef_le_trace_smul_one`,
  `isCompact_setOf_isDensityMatrix`.
- **Pure states and Uhlmann fidelity**:
  `pureState`, `IsPureState`, `isPureState_of_isDensityMatrix_of_mul_self`,
  `uhlmannFidelity`, `uhlmannFidelity_pureState_right`,
  `IsPureState.uhlmannFidelity_right`, `IsPureState.uhlmannFidelity_left`,
  `uhlmannFidelity_le_one`.
- **Support projections and Douglas's lemma**:
  `suppProj`, `suppProj_mul_eq_iff_ker_le`, `exists_pos_smul_ge_iff_ker_le`,
  `hermTraceInner_suppProj_eq_one_iff`.
- **Resource sets**:
  `IsResourceSet`, `IsConvexResourceSet`, `IsAffineResourceSet`,
  `isAffineResourceSet_iff_span`.

## Source correspondence

- `probabilistic_long_quantum.tex`, Section 2.1
  (`\label{sec:prelim}`, lines 428–455): `IsResourceSet`, `IsConvexResourceSet`.
- Douglas's lemma (cited at line 608): `exists_pos_smul_ge_iff_ker_le`.
- Affine resource theories (Section 3.2, line 795): `IsAffineResourceSet`,
  `isAffineResourceSet_iff_span`.
- Uhlmann fidelity (Section 4, line 1046): `uhlmannFidelity`, `IsPureState.uhlmannFidelity_right`,
  `IsPureState.uhlmannFidelity_left`, `uhlmannFidelity_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

private lemma isDensityMatrix_trace_re {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : ρ.trace.re = 1 := hρ.re_trace

private lemma isHermitian_trace_re_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : A.trace.re = ∑ j : m, hA.eigenvalues j := by
  have h1 := hA.trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one] at h1
  rw [h1, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _

/-! ### 1. Density-Matrix Order and Compactness -/

section DensityOrder

/-- Any positive semidefinite complex matrix satisfies `A ≤ (Re Tr A) • 1`. -/
theorem posSemidef_le_trace_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : A ≤ A.trace.re • (1 : Matrix m m ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine le_algebraMap_of_spectrum_le (fun x hx ↦ ?_) hA.isHermitian.isSelfAdjoint
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [isHermitian_trace_re_eq_sum_eigenvalues hA.isHermitian]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Every density matrix is bounded above by the identity matrix `1` in the Loewner order. -/
theorem isDensityMatrix_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : ρ ≤ 1 := by
  have hle := posSemidef_le_trace_smul_one hρ.posSemidef
  rwa [isDensityMatrix_trace_re hρ, one_smul] at hle

/-- The set of density matrices on a finite index type `m` is compact. -/
theorem isCompact_setOf_isDensityMatrix (m : Type*) [Fintype m] :
    IsCompact {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
  classical
  have heq : {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} =
      Set.Icc (0 : Matrix m m ℂ) 1 ∩ {ρ : Matrix m m ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Matrix.isDensityMatrix_iff,
      Matrix.nonneg_iff_posSemidef]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, isDensityMatrix_le_one (Matrix.isDensityMatrix_iff.mpr ⟨h1, h2⟩)⟩,
      h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq
    (LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap m ℂ ℂ)) continuous_const)

end DensityOrder

/-! ### 2. Pure States and Uhlmann Fidelity -/

section PureStates

/-- Rank-one operator `|ψ⟩⟨ψ|` associated with `ψ : EuclideanSpace ℂ m`. -/
def pureState {m : Type*} (ψ : EuclideanSpace ℂ m) : Matrix m m ℂ :=
  (Matrix.HermFrobenius.outerSelf ψ).toMatrix

/-- Definitional unfolding of `pureState`. -/
theorem pureState_def {m : Type*} (ψ : EuclideanSpace ℂ m) :
    pureState ψ = (Matrix.HermFrobenius.outerSelf ψ).toMatrix := rfl

/-- Entrywise evaluation of `pureState ψ`. -/
@[simp, grind =]
theorem pureState_apply {m : Type*} (ψ : EuclideanSpace ℂ m) (i j : m) :
    pureState ψ i j = ψ.ofLp i * star (ψ.ofLp j) := rfl

/-- Every rank-one matrix `pureState ψ` is positive semidefinite. -/
theorem pureState_posSemidef {m : Type*} [Finite m] (ψ : EuclideanSpace ℂ m) :
    (pureState ψ).PosSemidef := Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf ψ

variable {m : Type*} [Fintype m]

/-- The trace of `pureState ψ` equals `‖ψ‖ ^ 2`. -/
theorem trace_pureState (ψ : EuclideanSpace ℂ m) : (pureState ψ).trace = (‖ψ‖ : ℂ) ^ 2 := by
  have hnorm : (‖ψ‖ ^ 2 : ℝ) = ∑ i : m, ‖ψ.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq ψ
  have hcast : ((‖ψ‖ : ℂ) ^ 2) = (((‖ψ‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast, hnorm, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, pureState_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
  rfl

/-- For a unit vector `ψ`, `pureState ψ` is a density matrix. -/
theorem isDensityMatrix_pureState {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    (pureState ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨pureState_posSemidef ψ, by rw [trace_pureState, hψ, Complex.ofReal_one, one_pow]⟩

private lemma pureState_mul_pureState (ψ φ : EuclideanSpace ℂ m) :
    pureState ψ * pureState φ = inner ℂ ψ φ • Matrix.vecMulVec ψ.ofLp (star φ.ofLp) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', Pi.star_apply, RCLike.star_def]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma pureState_mul_self_general (ψ : EuclideanSpace ℂ m) :
    pureState ψ * pureState ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) • pureState ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ k : m, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))) =
      (∑ k : m, star (ψ.ofLp k) * ψ.ofLp k) * (ψ.ofLp i * star (ψ.ofLp j)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : (∑ k : m, star (ψ.ofLp k) * ψ.ofLp k) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
    rfl
  rw [hsum, hnorm]

/-- For a unit vector `ψ`, `pureState ψ` is idempotent. -/
theorem pureState_mul_self {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  rw [pureState_mul_self_general, hψ, one_pow, Complex.ofReal_one, one_smul]

/-- Hermitian trace inner product with `pureState ψ` on the left equals `⟨ψ, A ψ⟩`. -/
theorem hermTraceInner_pureState_left (ψ : EuclideanSpace ℂ m) (A : Matrix m m ℂ) :
    Matrix.hermTraceInner (pureState ψ) A = (star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp).re := by
  rw [Matrix.hermTraceInner_comm, Matrix.hermTraceInner_def]
  congr 1
  simp only [pureState_def, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Hermitian trace inner product with `pureState ψ` on the right equals `⟨ψ, A ψ⟩`. -/
theorem hermTraceInner_pureState_right (A : Matrix m m ℂ) (ψ : EuclideanSpace ℂ m) :
    Matrix.hermTraceInner A (pureState ψ) = (star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp).re := by
  rw [Matrix.hermTraceInner_comm]; exact hermTraceInner_pureState_left ψ A

/-- A matrix `ρ` is a pure quantum state if `ρ = |ψ⟩⟨ψ|` for some unit vector `ψ`. -/
def IsPureState (ρ : Matrix m m ℂ) : Prop :=
  ∃ ψ : EuclideanSpace ℂ m, ‖ψ‖ = 1 ∧ ρ = pureState ψ

/-- Definitional unfolding of `IsPureState`. -/
theorem isPureState_def (ρ : Matrix m m ℂ) :
    IsPureState ρ = ∃ ψ : EuclideanSpace ℂ m, ‖ψ‖ = 1 ∧ ρ = pureState ψ := rfl

/-- Characterization of `IsPureState`. -/
theorem isPureState_iff {ρ : Matrix m m ℂ} :
    IsPureState ρ ↔ ∃ ψ : EuclideanSpace ℂ m, ‖ψ‖ = 1 ∧ ρ = pureState ψ := Iff.rfl

/-- Every pure state is a density matrix. -/
theorem IsPureState.isDensityMatrix {ρ : Matrix m m ℂ} (hρ : IsPureState ρ) :
    ρ.IsDensityMatrix := by
  obtain ⟨ψ, hψ, rfl⟩ := hρ; exact isDensityMatrix_pureState hψ

/-- Every pure state is positive semidefinite. -/
theorem IsPureState.posSemidef {ρ : Matrix m m ℂ} (hρ : IsPureState ρ) : ρ.PosSemidef :=
  hρ.isDensityMatrix.posSemidef

/-- Every pure state has trace `1`. -/
theorem IsPureState.trace {ρ : Matrix m m ℂ} (hρ : IsPureState ρ) : ρ.trace = 1 :=
  hρ.isDensityMatrix.trace

/-- Every pure state is an idempotent projector (`ρ * ρ = ρ`). -/
theorem IsPureState.mul_self {ρ : Matrix m m ℂ} (hρ : IsPureState ρ) : ρ * ρ = ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := hρ; exact pureState_mul_self hψ

private lemma conj_pureState (B : Matrix m m ℂ) (ψ : EuclideanSpace ℂ m) :
    B * pureState ψ * Bᴴ = pureState (WithLp.toLp 2 (B *ᵥ ψ.ofLp)) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma sum_pureState_orthonormal_posSemidef {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {v : ι → EuclideanSpace ℂ m}
    (horth : ∀ i ∈ s, ∀ j ∈ s, inner ℂ (v i) (v j) = if i = j then 1 else 0) :
    (∑ i ∈ s, pureState (v i)).PosSemidef ∧
      (∑ i ∈ s, pureState (v i)) * (∑ i ∈ s, pureState (v i)) = ∑ i ∈ s, pureState (v i) := by
  classical
  refine ⟨Matrix.posSemidef_sum s fun i _ ↦ pureState_posSemidef (v i), ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [pureState_mul_pureState, horth i hi i hi]; simp; rfl
  · intro j hj hji
    rw [pureState_mul_pureState, horth i hi j hj]
    split_ifs with h
    · exact False.elim (hji h.symm)
    · rw [zero_smul]
  · intro hni; exact False.elim (hni hi)

end PureStates

section Fidelity

private lemma hermitian_eq_sum_eigenvalues_pureState {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    ρ = ∑ k : m, (hρ.eigenvalues k : ℂ) • pureState (hρ.eigenvectorBasis k) := by
  ext i j
  rw [hρ.apply_eq_sum_eigenvalues i j]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul,
    hρ.eigenvectorUnitary_apply, mul_assoc]
  rfl

private lemma isHermitian_eigenvalue_zero_or_one_of_mul_self {m : Type*} [Fintype m]
    [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) (k : m) :
    hρ.eigenvalues k = 0 ∨ hρ.eigenvalues k = 1 := by
  let b := hρ.eigenvectorBasis
  let ev := hρ.eigenvalues
  have hk1 : ρ *ᵥ (b k).ofLp = (ev k : ℂ) • (b k).ofLp := by
    simpa [b, ev, Complex.real_smul] using hρ.mulVec_eigenvectorBasis k
  have hk2 : (ρ * ρ) *ᵥ (b k).ofLp = (ev k ^ 2 : ℂ) • (b k).ofLp := by
    rw [← Matrix.mulVec_mulVec, hk1, Matrix.mulVec_smul, hk1, smul_smul, sq]
  rw [hidem, hk1] at hk2
  have hne : (b k).ofLp ≠ 0 := fun h0 ↦
    hρ.eigenvectorBasis.orthonormal.ne_zero k ((WithLp.ofLp_eq_zero 2).mp h0)
  have hsc : (ev k : ℂ) = (ev k : ℂ) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi' := congrFun hk2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi'
    exact mul_right_cancel₀ hi hi'
  have hreal : ev k = ev k ^ 2 := by exact_mod_cast hsc
  rcases mul_eq_zero.mp (show ev k * (ev k - 1) = 0 by linarith) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- An idempotent density matrix is a pure state. -/
theorem isPureState_of_isDensityMatrix_of_mul_self {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hidem : ρ * ρ = ρ) : IsPureState ρ := by
  classical
  have hρ_herm : ρ.IsHermitian := hρ.isHermitian
  let b := hρ_herm.eigenvectorBasis
  let ev := hρ_herm.eigenvalues
  have hev_idem := isHermitian_eigenvalue_zero_or_one_of_mul_self hρ_herm hidem
  let S : Finset m := Finset.univ.filter (fun k ↦ ev k ≠ 0)
  have hcard : S.card = 1 := by
    have hsum : (∑ k : m, ev k) = (S.card : ℝ) := by
      have hfilt : (∑ k : m, ev k) = ∑ k ∈ S, ev k := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; exact hk
      have h1 : ∀ k ∈ S, ev k = 1 := fun k hk ↦
        (hev_idem k).resolve_left (Finset.mem_filter.mp hk).2
      rw [hfilt, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_injective (R := ℝ) (by rw [Nat.cast_one, ← hsum,
      ← isHermitian_trace_re_eq_sum_eigenvalues hρ_herm, isDensityMatrix_trace_re hρ])
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨b k₀, hρ_herm.eigenvectorBasis.orthonormal.1 k₀, ?_⟩
  rw [hermitian_eq_sum_eigenvalues_pureState hρ_herm]
  have hsum_eq : (∑ k : m, (ev k : ℂ) • pureState (b k)) =
      ∑ k ∈ S, (ev k : ℂ) • pureState (b k) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  rw [hsum_eq, hk₀, Finset.sum_singleton]
  have hk₀_mem : k₀ ∈ S := by rw [hk₀]; exact Finset.mem_singleton_self k₀
  have hk₀_ev : ev k₀ = 1 := (hev_idem k₀).resolve_left (Finset.mem_filter.mp hk₀_mem).2
  simp [b, hk₀_ev]

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma posSemidef_le_one_of_mul_self {P : Matrix m m ℂ}
    (hP : P.PosSemidef) (hidem : P * P = P) : P ≤ 1 := by
  rw [Matrix.le_iff]
  have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq]
    noncomm_ring [hidem]
  exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - P)

/-- Uhlmann fidelity `F(ρ, σ) = (Tr √(√ρ σ √ρ))²` between complex matrices. -/
noncomputable def uhlmannFidelity (ρ σ : Matrix m m ℂ) : ℝ :=
  ((CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re) ^ 2

/-- Definitional unfolding of `uhlmannFidelity`. -/
theorem uhlmannFidelity_def (ρ σ : Matrix m m ℂ) :
    uhlmannFidelity ρ σ = ((CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re) ^ 2 := rfl

/-- Uhlmann fidelity is always nonnegative. -/
theorem uhlmannFidelity_nonneg (ρ σ : Matrix m m ℂ) : 0 ≤ uhlmannFidelity ρ σ := sq_nonneg _

/-- Uhlmann fidelity of a density matrix with itself equals `1`. -/
theorem uhlmannFidelity_self {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    uhlmannFidelity ρ ρ = 1 := by
  rw [uhlmannFidelity_def]
  have hρ_nn : 0 ≤ ρ := hρ.posSemidef.nonneg
  have hsq : CFC.sqrt ρ * ρ * CFC.sqrt ρ = ρ * ρ := by
    calc CFC.sqrt ρ * ρ * CFC.sqrt ρ
        = CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt ρ := by
          rw [CFC.sqrt_mul_sqrt_self ρ hρ_nn]
      _ = (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt ρ * CFC.sqrt ρ) := by simp only [mul_assoc]
      _ = ρ * ρ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ_nn]
  have hρ2_nn : 0 ≤ ρ * ρ := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (by rw [hρ.isHermitian.eq] : ρᴴ * ρ = ρ * ρ) ▸ Matrix.posSemidef_conjTranspose_mul_self ρ
  rw [hsq, (CFC.sqrt_eq_iff (ρ * ρ) ρ hρ2_nn hρ_nn).mpr rfl, isDensityMatrix_trace_re hρ, one_pow]

/-- Uhlmann fidelity between a positive semidefinite matrix `τ` and a rank-one operator `|ψ⟩⟨ψ|`
equals `⟨ψ, τ ψ⟩ = hermTraceInner τ (pureState ψ)`. -/
theorem uhlmannFidelity_pureState_right {τ : Matrix m m ℂ} (hτ : τ.PosSemidef)
    (ψ : EuclideanSpace ℂ m) :
    uhlmannFidelity τ (pureState ψ) = Matrix.hermTraceInner τ (pureState ψ) := by
  rw [uhlmannFidelity_def]
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 (CFC.sqrt τ *ᵥ ψ.ofLp)
  have hconj : CFC.sqrt τ * pureState ψ * CFC.sqrt τ = pureState v := by
    conv_lhs => rhs; rw [← (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian.eq]
    exact conj_pureState (CFC.sqrt τ) ψ
  have hsqrt_v : CFC.sqrt (pureState v) = (‖v‖⁻¹ : ℝ) • pureState v := by
    let X : Matrix m m ℂ := (‖v‖⁻¹ : ℝ) • pureState v
    have hP_nn : 0 ≤ pureState v := (pureState_posSemidef v).nonneg
    have hX_nn : 0 ≤ X := smul_nonneg (inv_nonneg.mpr (norm_nonneg v)) hP_nn
    have hXX : X * X = pureState v := by
      by_cases hv : v = 0
      · have hp0 : pureState (0 : EuclideanSpace ℂ m) = 0 := by ext i j; simp
        simp [X, hv, hp0]
      · have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        calc X * X = (‖v‖⁻¹ * ‖v‖⁻¹ : ℝ) • (pureState v * pureState v) := by
              simp only [X, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          _ = (‖v‖⁻¹ * ‖v‖⁻¹ : ℝ) • (((‖v‖ ^ 2 : ℝ) : ℂ) • pureState v) := by
              rw [pureState_mul_self_general v]
          _ = (((‖v‖⁻¹ * ‖v‖⁻¹) * ‖v‖ ^ 2 : ℝ) : ℂ) • pureState v := by
              rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
          _ = pureState v := by
              have h1 : (‖v‖⁻¹ * ‖v‖⁻¹) * ‖v‖ ^ 2 = 1 := by field_simp [hnorm_ne]
              rw [h1, Complex.ofReal_one, one_smul]
    exact (CFC.sqrt_eq_iff (pureState v) X hP_nn hX_nn).mpr hXX
  have hsq_tr : ((CFC.sqrt (pureState v)).trace.re) ^ 2 = (pureState v).trace.re := by
    rw [hsqrt_v, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_pureState]
    have hre : (((‖v‖ : ℂ) ^ 2)).re = ‖v‖ ^ 2 := by
      have hcast : ((‖v‖ : ℂ) ^ 2) = (((‖v‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have h1 : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp [hnorm_ne]
      rw [h1]
  rw [hconj, hsq_tr, ← hconj, hτ.trace_sqrt_mul_mul_sqrt (pureState ψ), Matrix.trace_mul_comm]
  rfl

/-- Uhlmann fidelity with a pure state on the right equals `hermTraceInner τ φ`. -/
theorem IsPureState.uhlmannFidelity_right {τ φ : Matrix m m ℂ}
    (hτ : τ.PosSemidef) (hφ : IsPureState φ) :
    uhlmannFidelity τ φ = Matrix.hermTraceInner τ φ := by
  obtain ⟨ψ, _, rfl⟩ := hφ; exact uhlmannFidelity_pureState_right hτ ψ

/-- Uhlmann fidelity with a pure state on the left equals `hermTraceInner φ τ`. -/
theorem IsPureState.uhlmannFidelity_left {φ τ : Matrix m m ℂ}
    (hφ : IsPureState φ) (hτ : τ.PosSemidef) :
    uhlmannFidelity φ τ = Matrix.hermTraceInner φ τ := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  rw [uhlmannFidelity_def]
  have hP_nn : 0 ≤ pureState ψ := (pureState_posSemidef ψ).nonneg
  have hsqrtP : CFC.sqrt (pureState ψ) = pureState ψ :=
    (CFC.sqrt_eq_iff (pureState ψ) (pureState ψ) hP_nn hP_nn).mpr (pureState_mul_self hψ)
  rw [hsqrtP]
  have hmid : pureState ψ * τ * pureState ψ = (τ * pureState ψ).trace • pureState ψ := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  set c : ℝ := Matrix.hermTraceInner τ (pureState ψ)
  have htr_real : (τ * pureState ψ).trace = (c : ℂ) := by
    change (τ * pureState ψ).trace = ((Matrix.hermTraceInner τ (pureState ψ) : ℝ) : ℂ)
    rw [Matrix.hermTraceInner_def]
    refine Complex.ext rfl ?_
    simp only [Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, (pureState_posSemidef ψ).isHermitian.eq, hτ.isHermitian.eq,
      Matrix.trace_mul_comm])
  have hc_nn : 0 ≤ c := hτ.hermTraceInner_nonneg (pureState_posSemidef ψ)
  let Y : Matrix m m ℂ := (Real.sqrt c : ℂ) • pureState ψ
  have hC_nn : 0 ≤ (c : ℂ) • pureState ψ := by
    rw [Complex.coe_smul]; exact (Matrix.PosSemidef.smul (pureState_posSemidef ψ) hc_nn).nonneg
  have hY_nn : 0 ≤ Y := by
    dsimp only [Y]; rw [Complex.coe_smul]
    exact (Matrix.PosSemidef.smul (pureState_posSemidef ψ) (Real.sqrt_nonneg c)).nonneg
  have hYY : Y * Y = (c : ℂ) • pureState ψ := by
    dsimp only [Y]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pureState_mul_self hψ]
    have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc_nn
    rw [hsq]
  have hsqrtY : CFC.sqrt ((c : ℂ) • pureState ψ) = Y :=
    (CFC.sqrt_eq_iff ((c : ℂ) • pureState ψ) Y hC_nn hY_nn).mpr hYY
  have hY_tr : Y.trace.re = Real.sqrt c := by
    dsimp only [Y]
    rw [Matrix.trace_smul, smul_eq_mul, trace_pureState, hψ, Complex.ofReal_one, one_pow,
      mul_one, Complex.ofReal_re]
  rw [hmid, htr_real, hsqrtY, hY_tr, Real.sq_sqrt hc_nn, Matrix.hermTraceInner_comm]

/-- Uhlmann fidelity between any two density matrices is at most `1`. -/
theorem uhlmannFidelity_le_one {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : uhlmannFidelity ρ σ ≤ 1 := by
  classical
  rw [uhlmannFidelity_def]
  have hsqrtρ_herm : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsqrtσ_herm : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  let M : Matrix m m ℂ := CFC.sqrt ρ * σ * CFC.sqrt ρ
  have hM_psd : M.PosSemidef := by
    have h1 : (CFC.sqrt ρ)ᴴ * σ * CFC.sqrt ρ = M := by rw [hsqrtρ_herm.eq]
    exact h1 ▸ hσ.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt ρ)
  let S : Matrix m m ℂ := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  let u := hS_herm.eigenvectorBasis
  let s := hS_herm.eigenvalues
  let Ipos : Finset m := Finset.univ.filter (fun i ↦ 0 < s i)
  let B : Matrix m m ℂ := CFC.sqrt σ * CFC.sqrt ρ
  have hBHB : Bᴴ * B = M := by
    simp only [B, M, Matrix.conjTranspose_mul, hsqrtρ_herm.eq, hsqrtσ_herm.eq, mul_assoc]
    rw [← mul_assoc (CFC.sqrt σ) (CFC.sqrt σ) (CFC.sqrt ρ),
      CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
  let v : m → EuclideanSpace ℂ m := fun i ↦ WithLp.toLp 2 ((s i : ℂ)⁻¹ • (B *ᵥ (u i).ofLp))
  have hv_orth : ∀ i ∈ Ipos, ∀ j ∈ Ipos, inner ℂ (v i) (v j) = if i = j then 1 else 0 := by
    intro i hi j hj
    have hsi : 0 < s i := (Finset.mem_filter.mp hi).2
    have hSj : M *ᵥ (u j).ofLp = (s j ^ 2 : ℂ) • (u j).ofLp := by
      have h1 : S *ᵥ (u j).ofLp = (s j : ℂ) • (u j).ofLp := by
        simpa [u, s, Complex.real_smul] using hS_herm.mulVec_eigenvectorBasis j
      rw [← hSS, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sq]
    have hdot : star (v i).ofLp ⬝ᵥ (v j).ofLp =
        (star (s i : ℂ)⁻¹ * (s j : ℂ)⁻¹ * (s j : ℂ) ^ 2) * (star (u i).ofLp ⬝ᵥ (u j).ofLp) := by
      have hmul : star (v i).ofLp ⬝ᵥ (v j).ofLp =
          star (s i : ℂ)⁻¹ * (s j : ℂ)⁻¹ * (star (u i).ofLp ⬝ᵥ (Bᴴ * B) *ᵥ (u j).ofLp) := by
        dsimp only [v]
        rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, star_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
        ring
      rw [hmul, hBHB, hSj, dotProduct_smul, smul_eq_mul]
      ring
    have hu_ij : star (u i).ofLp ⬝ᵥ (u j).ofLp = if i = j then 1 else 0 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      exact orthonormal_iff_ite.mp hS_herm.eigenvectorBasis.orthonormal i j
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct] at hdot
    rw [hdot, hu_ij]
    by_cases hij : i = j
    · subst hij
      have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi.ne'
      simp only [↓reduceIte, mul_one, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
      field_simp [hne]
    · simp [hij]
  let U : Matrix m m ℂ := ∑ i ∈ Ipos, Matrix.vecMulVec (v i).ofLp (star (u i).ofLp)
  have hUH : Uᴴ = ∑ i ∈ Ipos, Matrix.vecMulVec (u i).ofLp (star (v i).ofLp) := by
    simp only [U, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hUHU : Uᴴ * U = ∑ i ∈ Ipos, pureState (u i) := by
    rw [hUH, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have hmul : Matrix.vecMulVec (u i).ofLp (star (v i).ofLp) *
          Matrix.vecMulVec (v i).ofLp (star (u i).ofLp) =
          inner ℂ (v i) (v i) • pureState (u i) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, pureState_apply,
          smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, hv_orth i hi i hi]; simp
    · intro j hj hji
      have hmul : Matrix.vecMulVec (u i).ofLp (star (v i).ofLp) *
          Matrix.vecMulVec (v j).ofLp (star (u j).ofLp) =
          inner ℂ (v i) (v j) • Matrix.vecMulVec (u i).ofLp (star (u j).ofLp) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
          smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, hv_orth i hi j hj]
      split_ifs with h
      · exact False.elim (hji h.symm)
      · rw [zero_smul]
    · intro hni; exact False.elim (hni hi)
  have hUHU_le : Uᴴ * U ≤ 1 := by
    rw [hUHU]
    obtain ⟨hP, hid⟩ := sum_pureState_orthonormal_posSemidef Ipos (v := u) fun i _ j _ ↦
      orthonormal_iff_ite.mp hS_herm.eigenvectorBasis.orthonormal i j
    exact posSemidef_le_one_of_mul_self hP hid
  let D : Matrix m m ℂ := U * CFC.sqrt ρ - CFC.sqrt σ
  have hD_tr : 0 ≤ (Dᴴ * D).trace.re := by
    simpa [Matrix.hermTraceInner_def] using
      (Matrix.posSemidef_conjTranspose_mul_self D).hermTraceInner_nonneg Matrix.PosSemidef.one
  have hD_exp : Dᴴ * D = CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ + CFC.sqrt σ * CFC.sqrt σ -
      CFC.sqrt ρ * Uᴴ * CFC.sqrt σ - CFC.sqrt σ * U * CFC.sqrt ρ := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hsqrtρ_herm.eq, hsqrtσ_herm.eq]
    noncomm_ring
  have htr1 : (CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ).trace.re ≤ 1 := by
    rw [hρ.posSemidef.trace_sqrt_mul_mul_sqrt (Uᴴ * U), Matrix.trace_mul_comm]
    have hsub := hρ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hUHU_le)
    rw [Matrix.hermTraceInner_sub_right] at hsub
    have h1 : Matrix.hermTraceInner ρ 1 = 1 := by
      rw [Matrix.hermTraceInner_def, Matrix.mul_one, isDensityMatrix_trace_re hρ]
    change Matrix.hermTraceInner ρ (Uᴴ * U) ≤ 1; linarith
  have htr2 : (CFC.sqrt σ * CFC.sqrt σ).trace.re = 1 := by
    rw [CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, isDensityMatrix_trace_re hσ]
  have htr_S : S.trace.re = ∑ i ∈ Ipos, s i := by
    rw [isHermitian_trace_re_eq_sum_eigenvalues hS_herm]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hS_psd.eigenvalues_nonneg i)
  have hUHB : (Uᴴ * B).trace.re = S.trace.re := by
    rw [htr_S, hUH, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsi : 0 < s i := (Finset.mem_filter.mp hi).2
    have htr_i : (Matrix.vecMulVec (u i).ofLp (star (v i).ofLp) * B).trace =
        star (v i).ofLp ⬝ᵥ (B *ᵥ (u i).ofLp) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hv_norm : star (v i).ofLp ⬝ᵥ (v i).ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, hv_orth i hi i hi]; simp
    have hBv : B *ᵥ (u i).ofLp = (s i : ℂ) • (v i).ofLp := by
      simp only [v]
      have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi.ne'
      change _ = (s i : ℂ) • ((s i : ℂ)⁻¹ • (B *ᵥ (u i).ofLp))
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [htr_i, hBv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  have htr3 : (CFC.sqrt ρ * Uᴴ * CFC.sqrt σ).trace.re = S.trace.re := by
    have heq : (CFC.sqrt ρ * Uᴴ * CFC.sqrt σ).trace = (Uᴴ * B).trace := by
      rw [mul_assoc (CFC.sqrt ρ), Matrix.trace_mul_comm (CFC.sqrt ρ), ← mul_assoc]
    rw [heq, hUHB]
  have htr4 : (CFC.sqrt σ * U * CFC.sqrt ρ).trace.re = S.trace.re := by
    have hct : (CFC.sqrt σ * U * CFC.sqrt ρ)ᴴ = CFC.sqrt ρ * Uᴴ * CFC.sqrt σ := by
      simp only [Matrix.conjTranspose_mul, hsqrtρ_herm.eq, hsqrtσ_herm.eq, mul_assoc]
    have hre :
        (CFC.sqrt σ * U * CFC.sqrt ρ).trace.re = (CFC.sqrt ρ * Uᴴ * CFC.sqrt σ).trace.re := by
      rw [← hct, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hre, htr3]
  have hexp_re : (Dᴴ * D).trace.re = (CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ).trace.re +
      (CFC.sqrt σ * CFC.sqrt σ).trace.re - (CFC.sqrt ρ * Uᴴ * CFC.sqrt σ).trace.re -
      (CFC.sqrt σ * U * CFC.sqrt ρ).trace.re := by
    rw [hD_exp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.add_re]
  have htr_le : S.trace.re ≤ 1 := by linarith
  have htr_nn : 0 ≤ S.trace.re := by
    rw [htr_S]; exact Finset.sum_nonneg fun i _ ↦ hS_psd.eigenvalues_nonneg i
  nlinarith

end Fidelity

/-! ### 3. Support Projection and Douglas's Lemma -/

section SupportProjectionAndDouglas

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Orthogonal projection onto the support (range) of a Hermitian matrix `ρ` (and `0` otherwise). -/
noncomputable def suppProj (ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  if hρ : ρ.IsHermitian then
    ∑ i ∈ @Finset.filter m (fun i ↦ hρ.eigenvalues i ≠ 0) (Classical.decPred _) Finset.univ,
      pureState (hρ.eigenvectorBasis i)
  else 0

/-- Definitional unfolding of `suppProj`. -/
theorem suppProj_def (ρ : Matrix m m ℂ) :
    suppProj ρ = if hρ : ρ.IsHermitian then
      ∑ i ∈ @Finset.filter m (fun i ↦ hρ.eigenvalues i ≠ 0) (Classical.decPred _) Finset.univ,
        pureState (hρ.eigenvectorBasis i)
    else 0 := rfl

private lemma suppProj_eq_sum_of_isHermitian {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    suppProj ρ =
      ∑ i : m, if hρ.eigenvalues i = 0 then 0 else pureState (hρ.eigenvectorBasis i) := by
  classical
  rw [suppProj_def]
  split_ifs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs at * <;> simp_all

/-- `suppProj ρ` is positive semidefinite for every matrix `ρ`. -/
theorem suppProj_posSemidef (ρ : Matrix m m ℂ) : (suppProj ρ).PosSemidef := by
  by_cases hρ : ρ.IsHermitian
  · rw [suppProj_eq_sum_of_isHermitian hρ]
    refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact pureState_posSemidef _
  · rw [suppProj_def]
    split_ifs
    exact Matrix.PosSemidef.zero

/-- `suppProj ρ` is Hermitian for every matrix `ρ`. -/
theorem suppProj_isHermitian (ρ : Matrix m m ℂ) : (suppProj ρ).IsHermitian :=
  (suppProj_posSemidef ρ).isHermitian

/-- `suppProj ρ` is an idempotent projector (`suppProj ρ * suppProj ρ = suppProj ρ`). -/
theorem suppProj_mul_self (ρ : Matrix m m ℂ) : suppProj ρ * suppProj ρ = suppProj ρ := by
  by_cases hρ : ρ.IsHermitian
  · rw [suppProj_def]
    split_ifs
    refine (sum_pureState_orthonormal_posSemidef _ fun i _ j _ ↦ ?_).2
    exact orthonormal_iff_ite.mp hρ.eigenvectorBasis.orthonormal i j
  · rw [suppProj_def]
    split_ifs
    exact Matrix.zero_mul _

/-- `suppProj ρ ≤ 1` in the Loewner order. -/
theorem suppProj_le_one (ρ : Matrix m m ℂ) : suppProj ρ ≤ 1 :=
  posSemidef_le_one_of_mul_self (suppProj_posSemidef ρ) (suppProj_mul_self ρ)

/-- Left multiplication by `suppProj ρ` fixes any Hermitian matrix `ρ`. -/
theorem suppProj_mul {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) : suppProj ρ * ρ = ρ := by
  classical
  rw [suppProj_eq_sum_of_isHermitian hρ]
  conv_lhs => rhs; rw [hermitian_eq_sum_eigenvalues_pureState hρ]
  conv_rhs => rw [hermitian_eq_sum_eigenvalues_pureState hρ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hρ.eigenvalues i = 0
  · simp [hi]
  · split_ifs
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Algebra.mul_smul_comm, pureState_mul_self (hρ.eigenvectorBasis.orthonormal.1 i)]
    · intro j _ hji
      rw [Algebra.mul_smul_comm, pureState_mul_pureState,
        hρ.eigenvectorBasis.orthonormal.2 hji.symm, zero_smul, smul_zero]
    · intro hni; exact False.elim (hni (Finset.mem_univ i))

/-- Right multiplication by `suppProj ρ` fixes any Hermitian matrix `ρ`. -/
theorem mul_suppProj {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) : ρ * suppProj ρ = ρ := by
  have h := congrArg Matrix.conjTranspose (suppProj_mul hρ)
  rwa [Matrix.conjTranspose_mul, hρ.eq, (suppProj_isHermitian ρ).eq] at h

/-- For a density matrix `ρ`, `hermTraceInner (suppProj ρ) ρ = 1`. -/
theorem hermTraceInner_suppProj_self {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.hermTraceInner (suppProj ρ) ρ = 1 := by
  rw [Matrix.hermTraceInner_def, suppProj_mul hρ.isHermitian, isDensityMatrix_trace_re hρ]

/-- The support projection of a pure state `φ` is `φ` itself. -/
theorem IsPureState.suppProj_eq {φ : Matrix m m ℂ} (hφ : IsPureState φ) : suppProj φ = φ := by
  classical
  have hφ_herm : φ.IsHermitian := hφ.posSemidef.isHermitian
  have hev_idem := isHermitian_eigenvalue_zero_or_one_of_mul_self hφ_herm hφ.mul_self
  rw [suppProj_eq_sum_of_isHermitian hφ_herm]
  conv_rhs => rw [hermitian_eq_sum_eigenvalues_pureState hφ_herm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hev_idem k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For any matrix `ρ` and density matrix `σ`, `hermTraceInner (suppProj ρ) σ ≤ 1`. -/
theorem hermTraceInner_suppProj_le_one (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ}
    (hσ : σ.IsDensityMatrix) :
    Matrix.hermTraceInner (suppProj ρ) σ ≤ 1 := by
  have hsub := hσ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp (suppProj_le_one ρ))
  rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_comm σ (suppProj ρ)] at hsub
  have h1 : Matrix.hermTraceInner σ 1 = 1 := by
    rw [Matrix.hermTraceInner_def, Matrix.mul_one, isDensityMatrix_trace_re hσ]
  linarith

/-- For Hermitian matrices `ρ, σ`, `suppProj ρ * σ = σ` iff `ker ρ ⊆ ker σ`. -/
theorem suppProj_mul_eq_iff_ker_le {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    suppProj ρ * σ = σ ↔ LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  classical
  constructor
  · intro hmul x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hmul_right : σ * suppProj ρ = σ := by
      have h := congrArg Matrix.conjTranspose hmul
      rwa [Matrix.conjTranspose_mul, hσ.eq, (suppProj_isHermitian ρ).eq] at h
    have hproj_x : suppProj ρ *ᵥ x = 0 := by
      rw [suppProj_eq_sum_of_isHermitian hρ, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : hρ.eigenvalues k = 0
      · simp [hk]
      · split_ifs
        have hdot : star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ x = 0 := by
          have h1 : (star (hρ.eigenvectorBasis k).ofLp ᵥ* ρ) ⬝ᵥ x = 0 := by
            rw [← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
          have h2 : star (hρ.eigenvectorBasis k).ofLp ᵥ* ρ =
              (hρ.eigenvalues k : ℂ) • star (hρ.eigenvectorBasis k).ofLp := by
            have hstar := congrArg star (hρ.mulVec_eigenvectorBasis k)
            rw [Matrix.star_mulVec, hρ.eq] at hstar
            simpa [Complex.real_smul] using hstar
          rw [h2, smul_dotProduct, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hk)
        ext i
        simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.zero_apply]
        have heq : (∑ j : m, (hρ.eigenvectorBasis k).ofLp i *
            star ((hρ.eigenvectorBasis k).ofLp j) * x j) =
            (hρ.eigenvectorBasis k).ofLp i * (star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ x) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq, hdot, mul_zero]
    rw [← hmul_right, ← Matrix.mulVec_mulVec, hproj_x, Matrix.mulVec_zero]
  · intro hker
    have hmul_right : σ * suppProj ρ = σ := by
      ext i j
      let x : m → ℂ := Pi.single j 1
      let w : m → ℂ := x - suppProj ρ *ᵥ x
      have hw_ker : w ∈ LinearMap.ker ρ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_suppProj hρ, sub_self]
      have hw_sig := hker hw_ker
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_sig
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hw_sig
      have hi := congrFun hw_sig i
      simp only [x, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      exact hi.symm
    have h := congrArg Matrix.conjTranspose hmul_right
    rwa [Matrix.conjTranspose_mul, hσ.eq, (suppProj_isHermitian ρ).eq] at h

/-- For density matrices `ρ, σ`, `hermTraceInner (suppProj ρ) σ = 1` iff `ker ρ ⊆ ker σ`. -/
theorem hermTraceInner_suppProj_eq_one_iff {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.hermTraceInner (suppProj ρ) σ = 1 ↔
      LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  have h1 : Matrix.hermTraceInner σ 1 = 1 := by
    rw [Matrix.hermTraceInner_def, Matrix.mul_one, isDensityMatrix_trace_re hσ]
  have hsub : Matrix.hermTraceInner (suppProj ρ) σ = 1 ↔
      Matrix.hermTraceInner σ (1 - suppProj ρ) = 0 := by
    rw [Matrix.hermTraceInner_sub_right, h1, Matrix.hermTraceInner_comm]
    constructor <;> intro h <;> linarith
  rw [hsub,
    hσ.posSemidef.hermTraceInner_eq_zero_iff_mul_eq_zero (Matrix.le_iff.mp (suppProj_le_one ρ)),
    ← suppProj_mul_eq_iff_ker_le hρ.isHermitian hσ.isHermitian]
  constructor
  · intro h0
    have hright : σ * suppProj ρ = σ := (sub_eq_zero.mp (by simpa [Matrix.mul_sub] using h0)).symm
    have h := congrArg Matrix.conjTranspose hright
    rwa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, (suppProj_isHermitian ρ).eq] at h
  · intro hleft
    have hright : σ * suppProj ρ = σ := by
      have h := congrArg Matrix.conjTranspose hleft
      rwa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, (suppProj_isHermitian ρ).eq] at h
    rw [Matrix.mul_sub, Matrix.mul_one, hright, sub_self]

end SupportProjectionAndDouglas

/-- **Douglas's Lemma** for positive semidefinite complex matrices: there exists `c > 0` with
`σ ≤ c • ρ` if and only if `ker ρ ⊆ ker σ`. -/
theorem exists_pos_smul_ge_iff_ker_le {m : Type*} [Fintype m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (∃ c : ℝ, 0 < c ∧ σ ≤ c • ρ) ↔ LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker σ.mulVecLin := by
  classical
  have hsqrtσ_herm : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  constructor
  · rintro ⟨c, hc, hle⟩ x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hq_nn : 0 ≤ (star x ⬝ᵥ (c • ρ - σ) *ᵥ x).re :=
      (Matrix.le_iff.mp hle).re_dotProduct_nonneg x
    have hq_eq : star x ⬝ᵥ (c • ρ - σ) *ᵥ x = -(star x ⬝ᵥ σ *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hx, smul_zero, zero_sub, dotProduct_neg]
    have hσ_re_eq : (star x ⬝ᵥ σ *ᵥ x).re = 0 :=
      le_antisymm (by rw [hq_eq, Complex.neg_re] at hq_nn; linarith) (hσ.re_dotProduct_nonneg x)
    have hσ_dot : star x ⬝ᵥ σ *ᵥ x = 0 := Complex.ext hσ_re_eq
      ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
        (hσ.isHermitian.star_dotProduct_mulVec_comm x x))
    have hsq : star (CFC.sqrt σ *ᵥ x) ⬝ᵥ (CFC.sqrt σ *ᵥ x) = 0 := by
      rw [Matrix.star_mulVec, hsqrtσ_herm.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self σ hσ.nonneg, hσ_dot]
    have hsqrt_x : CFC.sqrt σ *ᵥ x = 0 := by
      ext i
      have hsum : ∑ j : m, ‖(CFC.sqrt σ *ᵥ x) j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq
        simp only [dotProduct, Complex.re_sum, Complex.zero_re] at hre
        refine Eq.trans ?_ hre
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : star (CFC.sqrt σ *ᵥ x) j * (CFC.sqrt σ *ᵥ x) j =
            (((‖(CFC.sqrt σ *ᵥ x) j‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Pi.star_apply, mul_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
          rfl
        rw [hmul, Complex.ofReal_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)))
    rw [← CFC.sqrt_mul_sqrt_self σ hσ.nonneg, ← Matrix.mulVec_mulVec, hsqrt_x, Matrix.mulVec_zero]
  · intro hker
    let P : Matrix m m ℂ := suppProj ρ
    have hP_σ : P * σ = σ := (suppProj_mul_eq_iff_ker_le hρ.isHermitian hσ.isHermitian).mpr hker
    have hσ_P : σ * P = σ := by
      have h := congrArg Matrix.conjTranspose hP_σ
      rwa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, (suppProj_isHermitian ρ).eq] at h
    let M : ℝ := σ.trace.re + 1
    have htr_nn : 0 ≤ σ.trace.re := by
      simpa [Matrix.hermTraceInner_def] using hσ.hermTraceInner_nonneg Matrix.PosSemidef.one
    have hM_pos : 0 < M := by linarith
    have hσ_le_MP : σ ≤ M • P := by
      have hσ_le_M : σ ≤ M • (1 : Matrix m m ℂ) := (posSemidef_le_trace_smul_one hσ).trans
        (by rw [Matrix.le_iff, ← sub_smul]
            exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by simp [M]))
      rw [Matrix.le_iff]
      have hconj := (Matrix.le_iff.mp hσ_le_M).conjTranspose_mul_mul_same P
      have heq : Pᴴ * (M • (1 : Matrix m m ℂ) - σ) * P = M • P - σ := by
        rw [(suppProj_isHermitian ρ).eq, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
          smul_mul_assoc, Matrix.mul_one, suppProj_mul_self ρ, hP_σ, hσ_P]
      rwa [heq] at hconj
    let S : Finset m := Finset.univ.filter (fun i ↦ hρ.isHermitian.eigenvalues i ≠ 0)
    let r : ℝ := if hS : S.Nonempty then S.inf' hS (fun i ↦ hρ.isHermitian.eigenvalues i) else 1
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with hS
      · rw [Finset.lt_inf'_iff]
        exact fun i hi ↦ lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Finset.mem_filter.mp hi).2.symm
      · exact zero_lt_one
    have hP_le_ρ : P ≤ r⁻¹ • ρ := by
      rw [Matrix.le_iff]
      have hP_eq : P = ∑ i ∈ S, pureState (hρ.isHermitian.eigenvectorBasis i) := by
        dsimp only [P]
        rw [suppProj_eq_sum_of_isHermitian hρ.isHermitian, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs at * <;> simp_all
      have hρ_eq : ρ = ∑ i ∈ S, (hρ.isHermitian.eigenvalues i : ℂ) •
          pureState (hρ.isHermitian.eigenvectorBasis i) := by
        conv_lhs => rw [hermitian_eq_sum_eigenvalues_pureState hρ.isHermitian]
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
      have hdiff_eq : r⁻¹ • ρ - P = ∑ i ∈ S, (r⁻¹ * hρ.isHermitian.eigenvalues i - 1 : ℝ) •
          pureState (hρ.isHermitian.eigenvectorBasis i) := by
        calc r⁻¹ • ρ - P
            = r⁻¹ • (∑ i ∈ S, (hρ.isHermitian.eigenvalues i : ℂ) •
                pureState (hρ.isHermitian.eigenvectorBasis i)) -
              ∑ i ∈ S, pureState (hρ.isHermitian.eigenvectorBasis i) := by
              conv_lhs => rw [hρ_eq, hP_eq]
          _ = ∑ i ∈ S, (r⁻¹ * hρ.isHermitian.eigenvalues i - 1 : ℝ) •
                pureState (hρ.isHermitian.eigenvectorBasis i) := by
              rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Complex.coe_smul, smul_smul]
              conv_lhs => rhs; rw [← one_smul ℝ (pureState (hρ.isHermitian.eigenvectorBasis i))]
              rw [← sub_smul]
      rw [hdiff_eq]
      refine Matrix.posSemidef_sum S fun i hi ↦ Matrix.PosSemidef.smul (pureState_posSemidef _) ?_
      have hr_le : r ≤ hρ.isHermitian.eigenvalues i := by
        dsimp only [r]
        split_ifs with hS
        · exact Finset.inf'_le _ hi
        · exact False.elim (hS ⟨i, hi⟩)
      have h1 : 1 ≤ r⁻¹ * hρ.isHermitian.eigenvalues i := by
        have hmul := mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hr_pos.le)
        rwa [inv_mul_cancel₀ hr_pos.ne'] at hmul
      linarith
    refine ⟨M * r⁻¹, mul_pos hM_pos (inv_pos.mpr hr_pos), ?_⟩
    rw [mul_smul]
    exact hσ_le_MP.trans
      (by rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hP_le_ρ).smul hM_pos.le)

/-! ### 4. Resource Sets -/

section ResourceSets

variable {m : Type*} [Fintype m]

/-- A set of free quantum states `F ⊆ M_m(ℂ)` is a closed subset of density matrices. -/
def IsResourceSet (F : Set (Matrix m m ℂ)) : Prop :=
  (∀ σ ∈ F, σ.IsDensityMatrix) ∧ IsClosed F

/-- Definitional unfolding of `IsResourceSet`. -/
theorem isResourceSet_def (F : Set (Matrix m m ℂ)) :
    IsResourceSet F = ((∀ σ ∈ F, σ.IsDensityMatrix) ∧ IsClosed F) := rfl

/-- Characterization of `IsResourceSet`. -/
theorem isResourceSet_iff {F : Set (Matrix m m ℂ)} :
    IsResourceSet F ↔ (∀ σ ∈ F, σ.IsDensityMatrix) ∧ IsClosed F := Iff.rfl

/-- Every element of a resource set is a density matrix. -/
theorem IsResourceSet.isDensityMatrix {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F)
    {σ : Matrix m m ℂ} (hσ : σ ∈ F) : σ.IsDensityMatrix := hF.1 σ hσ

/-- Every resource set is closed. -/
theorem IsResourceSet.isClosed {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) : IsClosed F := hF.2

/-- Every resource set is compact. -/
theorem IsResourceSet.isCompact {F : Set (Matrix m m ℂ)} (hF : IsResourceSet F) : IsCompact F :=
  (isCompact_setOf_isDensityMatrix m).of_isClosed_subset hF.isClosed hF.1

/-- A convex resource set is a closed convex subset of density matrices. -/
def IsConvexResourceSet (F : Set (Matrix m m ℂ)) : Prop := IsResourceSet F ∧ Convex ℝ F

/-- Definitional unfolding of `IsConvexResourceSet`. -/
theorem isConvexResourceSet_def (F : Set (Matrix m m ℂ)) :
    IsConvexResourceSet F = (IsResourceSet F ∧ Convex ℝ F) := rfl

/-- Characterization of `IsConvexResourceSet`. -/
theorem isConvexResourceSet_iff {F : Set (Matrix m m ℂ)} :
    IsConvexResourceSet F ↔ IsResourceSet F ∧ Convex ℝ F := Iff.rfl

/-- Underlying resource set of a convex resource set. -/
theorem IsConvexResourceSet.toIsResourceSet {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) :
    IsResourceSet F := hF.1

/-- Convexity of a convex resource set. -/
theorem IsConvexResourceSet.convex {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F) :
    Convex ℝ F := hF.2

/-- An affine resource set is a convex resource set equal to the intersection of its affine span
with the set of all density matrices. -/
def IsAffineResourceSet (F : Set (Matrix m m ℂ)) : Prop :=
  IsConvexResourceSet F ∧
    F = (affineSpan ℝ F : Set (Matrix m m ℂ)) ∩ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix}

/-- Definitional unfolding of `IsAffineResourceSet`. -/
theorem isAffineResourceSet_def (F : Set (Matrix m m ℂ)) :
    IsAffineResourceSet F = (IsConvexResourceSet F ∧
      F = (affineSpan ℝ F : Set (Matrix m m ℂ)) ∩ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix}) := rfl

/-- Characterization of `IsAffineResourceSet`. -/
theorem isAffineResourceSet_iff {F : Set (Matrix m m ℂ)} :
    IsAffineResourceSet F ↔ IsConvexResourceSet F ∧
      F = (affineSpan ℝ F : Set (Matrix m m ℂ)) ∩ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := Iff.rfl

/-- Underlying convex resource set of an affine resource set. -/
theorem IsAffineResourceSet.toIsConvexResourceSet {F : Set (Matrix m m ℂ)}
    (hF : IsAffineResourceSet F) : IsConvexResourceSet F := hF.1

/-- Membership in an affine resource set `F` is equivalent to lying in `Submodule.span ℝ F` and
being a trace-one positive semidefinite matrix. -/
theorem isAffineResourceSet_iff_span {F : Set (Matrix m m ℂ)} (hF : IsAffineResourceSet F)
    (X : Matrix m m ℂ) : X ∈ F ↔ X ∈ Submodule.span ℝ F ∧ X.PosSemidef ∧ X.trace = 1 := by
  classical
  constructor
  · intro hX
    have hdm := hF.toIsConvexResourceSet.toIsResourceSet.isDensityMatrix hX
    exact ⟨Submodule.subset_span hX, hdm.posSemidef, hdm.trace⟩
  · rintro ⟨hspan, hpsd, htr⟩
    obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hspan
    have hsum_w : ∑ σ ∈ c.support, c σ = 1 := by
      have htr_sum : X.trace = ∑ σ ∈ c.support, (c σ : ℂ) := by
        rw [← hc_sum, Finsupp.sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hσF : σ ∈ F := hc_supp (Finset.mem_coe.mpr hσ)
        rw [Matrix.trace_smul, Complex.real_smul,
          (hF.toIsConvexResourceSet.toIsResourceSet.isDensityMatrix hσF).trace, mul_one]
      rw [htr] at htr_sum
      exact Complex.ofReal_eq_one.mp (by rw [Complex.ofReal_sum]; exact htr_sum.symm)
    have haff : X ∈ affineSpan ℝ F := by
      have hcomb : c.support.affineCombination ℝ id c ∈ affineSpan ℝ (id '' F) :=
        affineCombination_mem_affineSpan_image hsum_w
          (fun σ _ hσ ↦ Finsupp.notMem_support_iff.mp fun hmem ↦ hσ (hc_supp hmem)) id
      rw [Set.image_id, Finset.affineCombination_eq_linear_combination _ _ _ hsum_w] at hcomb
      simpa [Finsupp.sum] using (hc_sum ▸ hcomb)
    rw [hF.2]
    exact ⟨haff, Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩⟩

end ResourceSets

end Papers.arxiv_2112_11321
