module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Algebra.Order.Round
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Average-Case QFT Verification and Worst-Case Phase Estimation

This module defines the core mathematical objects of Noah Linden and Ronald de Wolf,
*Average-Case Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation*
(`arXiv:2109.10215`, Quantum 6, 872, 2022):

## Main definitions

* `Papers.arxiv_2109_10215.QuantumChannel`: completely positive trace-preserving (CPTP) maps
  between finite-dimensional matrix algebras `Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`, with constructors
  for unitary channels (`ofUnitary`), Kraus channels (`ofKraus`), and convex combinations
  (`convexCombo`).
* `Papers.arxiv_2109_10215.fidelity`, `infidelity`: Uhlmann squared fidelity
  `F(ρ, σ) = (rootFidelity ρ σ)^2` and infidelity `1 - F(ρ, σ)`, reusing
  `Cslib.Quantum.rootFidelity`.
* `Papers.arxiv_2109_10215.fourierBasis`: the `n`-qubit Fourier basis state `|k̂⟩ = F_N |k⟩`
  for `N = 2^n`, reusing `Cslib.Quantum.qft`.
* `Papers.arxiv_2109_10215.bitsEquivZMod`: the big-endian binary equivalence
  `(Fin n → Bool) ≃ ZMod (2^n)` used to express `|k̂⟩` as an `n`-qubit product state (Eq. (1)).
* `Papers.arxiv_2109_10215.phaseState`: the phase-estimation state
  `N^{-1/2} ∑_j exp(2πi j θ) |j⟩` (Eq. (3)), and `controlledPowUnitary` for Eq. (2).
* `Papers.arxiv_2109_10215.pointwiseInfidelity`, `avgInfidelity`: pointwise and uniform average
  infidelity `η = E_k [1 - F(C(|k̂⟩⟨k̂|), F_N⁻¹ |k̂⟩⟨k̂| F_N)]` (Section 2, Eq. (4)).
* `Papers.arxiv_2109_10215.circleDist`: circular distance `|a - b| mod 1` on `ℝ / ℤ`.

## Main results

* `QuantumChannel.map_posSemidef`, `QuantumChannel.map_le_map`,
  `QuantumChannel.map_isDensityMatrix`: positivity, Loewner monotonicity (Footnote 6), and
  density-matrix preservation of channels.
* `fidelity_pureState`, `fidelity_pureState_ket`: `F(ρ, |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩` for pure states.
* `fourierBasis_eq_productState`: Eq. (1) (`eq:QFTproductstate`), product-state factorization of
  Fourier basis states.
* `controlledPowUnitary_prodState`: Eq. (2)–(3) (`eq:VcontrolledU`, `eq:Fourierstate`),
  preparation of `phaseState n (θ + λ)` via modified single-qubit gates and controlled `U^j`.
-/

public section

namespace Papers.arxiv_2109_10215

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker Real

/-! ### Quantum channels (CPTP maps) -/

section QuantumChannel

/-- Lift a linear map `Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ` blockwise to `Fin m × ι` matrices,
corresponding to `(id_m ⊗ Φ)`. -/
def blockMap {ι κ : Type*} (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (m : ℕ)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℂ) : Matrix (Fin m × κ) (Fin m × κ) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2

/-- A **quantum channel** from `ℂ^ι` to `ℂ^κ`: a completely positive, trace-preserving (CPTP)
`ℂ`-linear map `Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ` (Section 1.3, Footnote 2). -/
@[ext]
structure QuantumChannel (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] extends Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  /-- Complete positivity: `id_m ⊗ C` preserves positive semidefiniteness for every `m : ℕ`. -/
  completelyPositive' :
    ∀ (m : ℕ) (M : Matrix (Fin m × ι) (Fin m × ι) ℂ),
      M.PosSemidef → (blockMap toLinearMap m M).PosSemidef
  /-- Trace preservation: `Tr(C(ρ)) = Tr(ρ)` for all matrices `ρ`. -/
  trace_preserving' : ∀ ρ : Matrix ι ι ℂ, (toLinearMap ρ).trace = ρ.trace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

instance instFunLikeQuantumChannel :
    FunLike (QuantumChannel ι κ) (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  coe C := C.toLinearMap
  coe_injective C₁ C₂ h := by
    cases C₁
    cases C₂
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClassQuantumChannel :
    LinearMapClass (QuantumChannel ι κ) ℂ (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  map_add C := map_add C.toLinearMap
  map_smulₛₗ C := map_smulₛₗ C.toLinearMap

namespace QuantumChannel

/-- A quantum channel preserves the trace of every matrix. -/
theorem trace_map (C : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) : (C ρ).trace = ρ.trace :=
  C.trace_preserving' ρ

/-- A quantum channel preserves positive semidefiniteness (the `m = 1` case of complete
positivity). -/
theorem map_posSemidef (C : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (C ρ).PosSemidef := by
  let M : Matrix (Fin 1 × ι) (Fin 1 × ι) ℂ := ρ.submatrix Prod.snd Prod.snd
  have hM : M.PosSemidef := hρ.submatrix Prod.snd
  have hCM : (blockMap C.toLinearMap 1 M).PosSemidef := C.completelyPositive' 1 M hM
  have heq : C ρ = (blockMap C.toLinearMap 1 M).submatrix (fun i ↦ (0, i)) (fun i ↦ (0, i)) := by
    ext i j
    rfl
  rw [heq]
  exact hCM.submatrix (fun i ↦ (0, i))

/-- A quantum channel preserves the positive semidefinite (Loewner) ordering (Footnote 6). -/
@[gcongr]
theorem map_le_map (C : QuantumChannel ι κ) {σ ρ : Matrix ι ι ℂ} (h : σ ≤ ρ) : C σ ≤ C ρ := by
  rw [Matrix.le_iff] at h ⊢
  rw [← map_sub]
  exact C.map_posSemidef h

/-- A quantum channel maps density matrices to density matrices. -/
theorem map_isDensityMatrix (C : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (C ρ) :=
  ⟨C.map_posSemidef hρ.posSemidef, by rw [C.trace_map, hρ.trace_eq_one]⟩

/-- Monotonicity of `Re(Tr(M C(·)))` under the Loewner ordering for any positive semidefinite
operator `M` (Footnote 6). -/
theorem re_trace_mul_le (C : QuantumChannel ι κ) {M : Matrix κ κ ℂ} (hM : M.PosSemidef)
    {σ ρ : Matrix ι ι ℂ} (h : σ ≤ ρ) :
    (M * C σ).trace.re ≤ (M * C ρ).trace.re := by
  have hdiff : (C ρ - C σ).PosSemidef := Matrix.le_iff.mp (C.map_le_map h)
  have hnonneg : 0 ≤ (M * (C ρ - C σ)).trace.re :=
    (Complex.nonneg_iff.mp (hM.trace_mul_nonneg hdiff)).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnonneg
  linarith

/-- For any positive semidefinite `P ≤ 1` and `ρ ≥ 0`, `Re(Tr(P C(ρ))) ≤ Re(Tr(ρ))`. -/
theorem re_trace_mul_le_trace (C : QuantumChannel ι κ) {P : Matrix κ κ ℂ}
    (hP : P ≤ (1 : Matrix κ κ ℂ)) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (P * C ρ).trace.re ≤ ρ.trace.re := by
  have hsub : ((1 : Matrix κ κ ℂ) - P).PosSemidef := Matrix.le_iff.mp hP
  have hnonneg : 0 ≤ (((1 : Matrix κ κ ℂ) - P) * C ρ).trace.re :=
    (Complex.nonneg_iff.mp (hsub.trace_mul_nonneg (C.map_posSemidef hρ))).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, C.trace_map, Complex.sub_re] at hnonneg
  linarith

/-- A channel defined by a finite Kraus family `{K_a}_{a ∈ s}` with `∑_{a ∈ s} K_aᴴ K_a = 1`. -/
noncomputable def ofKraus {α : Type*} (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) : QuantumChannel ι κ where
  toFun ρ := ∑ a ∈ s, K a * ρ * (K a)ᴴ
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
  completelyPositive' m M hM := by
    have hblock :
        blockMap
          { toFun := fun ρ ↦ ∑ a ∈ s, K a * ρ * (K a)ᴴ
            map_add' := fun ρ σ ↦ by
              simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
            map_smul' := fun c ρ ↦ by
              simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
          m M =
          ∑ a ∈ s, ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K a) * M *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K a)ᴴ := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      simp only [blockMap, of_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        conjTranspose_kronecker, conjTranspose_one, conjTranspose_apply]
      rw [Finset.sum_eq_single a₂]
      · simp only [↓reduceIte, one_mul, of_apply]
        have hinner : ∀ x : ι,
            (∑ c : Fin m, ∑ y : ι,
                (if a₁ = c then (1 : ℂ) else 0) * K b i₁ y * M (c, y) (a₂, x)) =
              ∑ y : ι, K b i₁ y * M (a₁, y) (a₂, x) := fun x ↦ by
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro c _ hca
            exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hca]
          · intro h
            exact absurd (Finset.mem_univ a₁) h
        simp_rw [hinner]
      · intro c _ hca
        exact Finset.sum_eq_zero fun x _ ↦ by simp [hca]
      · intro h
        exact absurd (Finset.mem_univ a₂) h
    rw [hblock]
    exact posSemidef_sum s fun a _ ↦
      hM.mul_mul_conjTranspose_same ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K a)
  trace_preserving' ρ := by
    change (∑ a ∈ s, K a * ρ * (K a)ᴴ).trace = ρ.trace
    rw [Matrix.trace_sum]
    have hterm : ∀ a ∈ s, (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := fun a _ ↦ by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- Application formula for a Kraus channel. -/
theorem ofKraus_apply {α : Type*} (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) (ρ : Matrix ι ι ℂ) :
    ofKraus s K hK ρ = ∑ a ∈ s, K a * ρ * (K a)ᴴ := by
  rfl

/-- A unitary matrix `U` defines a quantum channel `ρ ↦ U ρ Uᴴ`. -/
noncomputable def ofUnitary (U : unitaryGroup ι ℂ) : QuantumChannel ι ι :=
  ofKraus {()} (fun _ ↦ (U : Matrix ι ι ℂ)) (by
    rw [Finset.sum_singleton, ← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp U.2)

/-- Application formula for a unitary channel. -/
theorem ofUnitary_apply (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    ofUnitary U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by
  simp [ofUnitary, ofKraus_apply]

/-- Unitary channel action on a pure state `|ψ⟩⟨ψ|`. -/
theorem ofUnitary_pureState (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ofUnitary U (pureState ψ) = pureState (unitaryEquiv U ψ) := by
  ext i j
  rw [ofUnitary_apply, pureState_apply, unitaryEquiv_apply]
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Convex combination `(1 - p) C₁ + p C₂` of two quantum channels for `p ∈ [0, 1]`. -/
noncomputable def convexCombo (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C₁ C₂ : QuantumChannel ι κ) : QuantumChannel ι κ where
  toFun ρ := ((1 - p : ℝ) : ℂ) • C₁ ρ + (p : ℂ) • C₂ ρ
  map_add' ρ σ := by
    simp only [map_add, smul_add]
    abel
  map_smul' c ρ := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_comm c]
  completelyPositive' m M hM := by
    have hblock :
        blockMap
          { toFun := fun ρ ↦ ((1 - p : ℝ) : ℂ) • C₁ ρ + (p : ℂ) • C₂ ρ
            map_add' := fun ρ σ ↦ by simp only [map_add, smul_add]; abel
            map_smul' := fun c ρ ↦ by
              simp only [map_smul, RingHom.id_apply, smul_add, smul_comm c] }
          m M =
          ((1 - p : ℝ) : ℂ) • blockMap C₁.toLinearMap m M +
          (p : ℂ) • blockMap C₂.toLinearMap m M := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      rfl
    rw [hblock]
    have h1 : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨by simp; linarith, rfl⟩
    have h2 : (0 : ℂ) ≤ (p : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨hp0, rfl⟩
    exact ((C₁.completelyPositive' m M hM).smul h1).add ((C₂.completelyPositive' m M hM).smul h2)
  trace_preserving' ρ := by
    change (((1 - p : ℝ) : ℂ) • C₁ ρ + (p : ℂ) • C₂ ρ).trace = ρ.trace
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, C₁.trace_map, C₂.trace_map,
      smul_eq_mul, smul_eq_mul, ← add_mul]
    push_cast
    ring

/-- Application formula for a convex combination of quantum channels. -/
theorem convexCombo_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C₁ C₂ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    convexCombo p hp0 hp1 C₁ C₂ ρ = ((1 - p : ℝ) : ℂ) • C₁ ρ + (p : ℂ) • C₂ ρ := by
  rfl

end QuantumChannel

end QuantumChannel

/-! ### Fidelity and infidelity -/

section Fidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Uhlmann fidelity `F(ρ, σ) = (Tr √(ρ^{1/2} σ ρ^{1/2}))² = (rootFidelity ρ σ)²`
(Section 2). -/
noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (rootFidelity ρ σ) ^ 2

/-- Infidelity `1 - F(ρ, σ)` (Section 2). -/
noncomputable def infidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  1 - fidelity ρ σ

/-- Fidelity is nonnegative. -/
theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

/-- Fidelity between density matrices is at most `1`. -/
theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  have h0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have h1 : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
  unfold fidelity
  nlinarith

/-- Fidelity is symmetric: `F(ρ, σ) = F(σ, ρ)`. -/
theorem fidelity_comm (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = fidelity σ ρ := by
  unfold fidelity rootFidelity
  have hP : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have htr : (CFC.sqrt ρ * CFC.sqrt σ).traceNorm = (CFC.sqrt σ * CFC.sqrt ρ).traceNorm := by
    rw [← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ), conjTranspose_mul, hP, hQ]
  rw [htr]

/-- For a positive semidefinite matrix `ρ` and a unit pure state `|ψ⟩`, the squared Uhlmann
fidelity simplifies to `F(ρ, |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩` (Section 2, line 177). -/
theorem fidelity_pureState {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    fidelity ρ (pureState ψ) = (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re := by
  let σ : Matrix ι ι ℂ := pureState ψ
  have hσ_psd : σ.PosSemidef := posSemidef_pureState ψ
  have hσ_idem : σ * σ = σ := pureState_mul_self_of_norm_eq_one ψ hψ
  have hsqrt_σ : CFC.sqrt σ = σ := CFC.sqrt_unique hσ_idem hσ_psd.nonneg
  let P : Matrix ι ι ℂ := CFC.sqrt ρ
  have hP_herm : Pᴴ = P :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hP_sq : P * P = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let c : ℝ := (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re
  have hc_nonneg : 0 ≤ c := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ψ.ofLp)).1
  have hc_eq : (c : ℂ) = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
    have h := Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ψ.ofLp)
    exact Complex.ext (Complex.ofReal_re c) (by rw [Complex.ofReal_im]; exact h.2)
  have hsandwich : (P * σ)ᴴ * (P * σ) = (c : ℂ) • σ := by
    calc (P * σ)ᴴ * (P * σ)
        = σ * ρ * σ := by
          rw [conjTranspose_mul, hσ_psd.isHermitian.eq, hP_herm, Matrix.mul_assoc,
            ← Matrix.mul_assoc P P σ, hP_sq, Matrix.mul_assoc]
      _ = (c : ℂ) • σ := by
          ext i j
          rw [hc_eq]
          simp only [σ, Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
            dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
  have hsqrt_prod : CFC.sqrt ((P * σ)ᴴ * (P * σ)) = (Real.sqrt c : ℂ) • σ := by
    rw [hsandwich]
    have hsc_nonneg : (0 : ℂ) ≤ (Real.sqrt c : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨Real.sqrt_nonneg c, rfl⟩
    refine CFC.sqrt_unique ?_ (hσ_psd.smul hsc_nonneg).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, hσ_idem, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc_nonneg]
  have hroot : rootFidelity ρ σ = Real.sqrt c := by
    unfold rootFidelity Matrix.traceNorm
    rw [hsqrt_σ]
    change (CFC.sqrt ((P * σ)ᴴ * (P * σ))).trace.re = Real.sqrt c
    rw [hsqrt_prod, Matrix.trace_smul, trace_pureState, hψ, one_pow, Complex.ofReal_one,
      smul_eq_mul, mul_one, Complex.ofReal_re]
  unfold fidelity
  rw [hroot, Real.sq_sqrt hc_nonneg]

/-- For a positive semidefinite matrix `ρ` and computational basis state `|k⟩`,
`F(ρ, |k⟩⟨k|) = Re(ρ_{k,k}) = POVM.basis.densityProb ρ k`. -/
theorem fidelity_pureState_ket {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (k : ι) :
    fidelity ρ (pureState (ket k)) = (ρ k k).re := by
  rw [fidelity_pureState hρ (norm_ket k)]
  simp [dotProduct, mulVec, ket_apply]

/-- `F(ρ, |k⟩⟨k|)` agrees with the computational-basis measurement probability `POVM.basis`. -/
theorem fidelity_pureState_ket_eq_densityProb {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (k : ι) :
    fidelity ρ (pureState (ket k)) = POVM.basis.densityProb ρ k := by
  rw [fidelity_pureState_ket hρ k, POVM.densityProb_basis]

end Fidelity

/-! ### Fourier basis states, product-state factorization (Eq. (1)), and phase states -/

section FourierBasis

/-- The `n`-qubit Fourier basis state `|k̂⟩ = F_N |k⟩` for `N = 2^n` and `k ∈ ZMod (2^n)`
(Section 1.2). -/
noncomputable def fourierBasis (n : ℕ) (k : ZMod (2 ^ n)) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  unitaryEquiv (qft (2 ^ n)) (ket k)

/-- Explicit amplitudes of `|k̂⟩`: `⟨j|k̂⟩ = exp(2πi · j k / 2^n) / √(2^n)`. -/
theorem fourierBasis_apply (n : ℕ) (k j : ZMod (2 ^ n)) :
    (fourierBasis n k).ofLp j =
      Complex.exp (2 * π * Complex.I * j.val * k.val / (2 ^ n : ℕ)) / Real.sqrt (2 ^ n : ℕ) := by
  rw [fourierBasis, unitaryEquiv_apply, mulVec, dotProduct]
  have hsingle :
      (∑ x : ZMod (2 ^ n), (qft (2 ^ n) : Matrix _ _ ℂ) j x * (ket k).ofLp x) =
        (qft (2 ^ n) : Matrix _ _ ℂ) j k := by
    rw [Finset.sum_eq_single k]
    · simp [ket_apply]
    · intro x _ hxk
      simp [ket_apply, hxk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsingle, qft_apply_eq_exp]

/-- Every Fourier basis state `|k̂⟩` is a unit vector. -/
theorem norm_fourierBasis (n : ℕ) (k : ZMod (2 ^ n)) : ‖fourierBasis n k‖ = 1 := by
  rw [fourierBasis, LinearIsometryEquiv.norm_map, norm_ket]

/-- The Fourier basis states `{|k̂⟩}_{k ∈ ZMod (2^n)}` form an orthonormal basis. -/
theorem orthonormal_fourierBasis (n : ℕ) : Orthonormal ℂ (fourierBasis n) := by
  have hket : Orthonormal ℂ (fun k : ZMod (2 ^ n) ↦ ket k) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, eq_comm]
  rw [orthonormal_iff_ite]
  intro i j
  rw [fourierBasis, fourierBasis, LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.mp hket i j

/-- Applying the inverse QFT `F_N⁻¹` to `|k̂⟩` recovers the computational basis state `|k⟩`. -/
theorem invQft_fourierBasis (n : ℕ) (k : ZMod (2 ^ n)) :
    unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k) = ket k := by
  ext j
  rw [fourierBasis, unitaryEquiv_apply, unitaryEquiv_apply, mulVec_mulVec]
  have hmul :
      (((qft (2 ^ n))⁻¹ : unitaryGroup (ZMod (2 ^ n)) ℂ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) *
        (qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp (qft (2 ^ n)).2
  rw [hmul, one_mulVec]

/-- Applying `F_N` after `F_N⁻¹` is the identity on state vectors. -/
theorem qft_invQft_apply (n : ℕ) (v : EuclideanSpace ℂ (ZMod (2 ^ n))) :
    unitaryEquiv (qft (2 ^ n)) (unitaryEquiv (qft (2 ^ n))⁻¹ v) = v := by
  ext j
  rw [unitaryEquiv_apply, unitaryEquiv_apply, mulVec_mulVec]
  have hmul :
      (qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) *
        (((qft (2 ^ n))⁻¹ : unitaryGroup (ZMod (2 ^ n)) ℂ) :
          Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) = 1 :=
    mem_unitaryGroup_iff.mp (qft (2 ^ n)).2
  rw [hmul, one_mulVec]

/-- Applying `F_N⁻¹` after `F_N` is the identity on state vectors. -/
theorem invQft_qft_apply (n : ℕ) (v : EuclideanSpace ℂ (ZMod (2 ^ n))) :
    unitaryEquiv (qft (2 ^ n))⁻¹ (unitaryEquiv (qft (2 ^ n)) v) = v := by
  ext j
  rw [unitaryEquiv_apply, unitaryEquiv_apply, mulVec_mulVec]
  have hmul :
      (((qft (2 ^ n))⁻¹ : unitaryGroup (ZMod (2 ^ n)) ℂ) :
          Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) *
        (qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp (qft (2 ^ n)).2
  rw [hmul, one_mulVec]

/-- `fourierBasis n k` is the image of `ket k` under `qft (2 ^ n)`. -/
theorem fourierBasis_eq_qft_ket (n : ℕ) (k : ZMod (2 ^ n)) :
    fourierBasis n k = unitaryEquiv (qft (2 ^ n)) (ket k) := by
  rfl

/-- Big-endian binary integer value `∑_{ℓ=0}^{n-1} b_ℓ · 2^{n - 1 - ℓ}` of an `n`-bit string. -/
def bitsToNat (n : ℕ) (b : Fin n → Bool) : ℕ :=
  ∑ l : Fin n, if b l then 2 ^ (n - 1 - l.val) else 0

/-- `bitsToNat n b < 2^n` for every `n`-bit string `b`. -/
theorem bitsToNat_lt (n : ℕ) (b : Fin n → Bool) : bitsToNat n b < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin m, if b i.succ then 2 ^ (m + 1 - 1 - i.succ.val) else 0) =
          bitsToNat m (fun i ↦ b i.succ) := by
      unfold bitsToNat
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : m + 1 - 1 - i.succ.val = m - 1 - i.val := by rw [Fin.val_succ]; omega
      rw [heq]
    rw [htail]
    have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
    rw [h0]
    have hlt := ih (fun i ↦ b i.succ)
    cases b 0 <;> simp <;> omega

/-- Inverse of `bitsToNat`: extract the `n` big-endian bits of `j < 2^n`. -/
def natToBits (n : ℕ) (j : ℕ) : Fin n → Bool :=
  fun l ↦ Nat.testBit j (n - 1 - l.val)

private theorem bitsToNat_natToBits (n : ℕ) (j : ℕ) (hj : j < 2 ^ n) :
    bitsToNat n (natToBits n j) = j := by
  induction n generalizing j with
  | zero =>
    simp [bitsToNat] at hj ⊢
    omega
  | succ m ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
    have htail :
        (∑ i : Fin m,
          if natToBits (m + 1) j i.succ then 2 ^ (m + 1 - 1 - i.succ.val) else 0) =
          bitsToNat m (natToBits m (j % 2 ^ m)) := by
      unfold bitsToNat natToBits
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : m + 1 - 1 - i.succ.val = m - 1 - i.val := by rw [Fin.val_succ]; omega
      have hlt_m : m - 1 - i.val < m := by omega
      rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hlt_m, Bool.true_and]
    rw [htail, ih (j % 2 ^ m) (Nat.mod_lt j (by positivity)), natToBits, h0]
    have hdiv : j / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hj
    have hdiv_cases : j / 2 ^ m = 0 ∨ j / 2 ^ m = 1 := by
      generalize j / 2 ^ m = d at hdiv
      omega
    have hbit : Nat.testBit j m = decide (j / 2 ^ m = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hdiv_cases with h | h <;> simp [h]
    rw [hbit]
    rcases hdiv_cases with h | h
    · rw [h]
      simp only [show ¬((0 : ℕ) = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      have hmod := Nat.div_add_mod j (2 ^ m)
      rw [h, mul_zero, zero_add] at hmod
      exact hmod
    · rw [h]
      simp only [decide_true, ↓reduceIte]
      have hmod := Nat.div_add_mod j (2 ^ m)
      rw [h, mul_one] at hmod
      exact hmod

private theorem natToBits_bitsToNat (n : ℕ) (b : Fin n → Bool) :
    natToBits n (bitsToNat n b) = b := by
  induction n with
  | zero =>
    funext l
    exact Fin.elim0 l
  | succ m ih =>
    have hsum :
        bitsToNat (m + 1) b =
          (if b 0 then 2 ^ m else 0) + bitsToNat m (fun i ↦ b i.succ) := by
      rw [bitsToNat, Fin.sum_univ_succ]
      have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
      rw [h0]
      congr 1
      unfold bitsToNat
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : m + 1 - 1 - i.succ.val = m - 1 - i.val := by rw [Fin.val_succ]; omega
      rw [heq]
    have hlt := bitsToNat_lt m (fun i ↦ b i.succ)
    funext l
    refine Fin.cases ?_ ?_ l
    · rw [natToBits]
      have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
      rw [h0, hsum, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.div_eq_of_lt hlt]
        simp
      · simp only [↓reduceIte]
        rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hlt]
        simp
    · intro i
      have heq : m + 1 - 1 - i.succ.val = m - 1 - i.val := by rw [Fin.val_succ]; omega
      have hlt_m : m - 1 - i.val < m := by omega
      have hmod : bitsToNat (m + 1) b % 2 ^ m = bitsToNat m (fun j ↦ b j.succ) := by
        rw [hsum]
        cases b 0 <;> simp [Nat.mod_eq_of_lt hlt]
      have htb :
          Nat.testBit (bitsToNat (m + 1) b) (m - 1 - i.val) =
            Nat.testBit (bitsToNat m (fun j ↦ b j.succ)) (m - 1 - i.val) := by
        rw [← hmod, Nat.testBit_mod_two_pow, decide_eq_true hlt_m, Bool.true_and]
      have hi := congrFun (ih (fun j ↦ b j.succ)) i
      simpa only [natToBits, heq, htb] using hi

/-- The big-endian binary equivalence between `n`-bit strings `Fin n → Bool` and `ZMod (2^n)`. -/
def bitsEquivZMod (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun b := (bitsToNat n b : ZMod (2 ^ n))
  invFun j := natToBits n j.val
  left_inv b := by
    change natToBits n ((bitsToNat n b : ZMod (2 ^ n)).val) = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt n b)]
    exact natToBits_bitsToNat n b
  right_inv j := by
    change (bitsToNat n (natToBits n j.val) : ZMod (2 ^ n)) = j
    rw [bitsToNat_natToBits n j.val j.val_lt, ZMod.natCast_zmod_val]

/-- The value of `bitsEquivZMod n b` as a natural number is `bitsToNat n b`. -/
theorem bitsEquivZMod_val (n : ℕ) (b : Fin n → Bool) :
    (bitsEquivZMod n b).val = bitsToNat n b := by
  change ((bitsToNat n b : ZMod (2 ^ n))).val = bitsToNat n b
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt n b)]

/-- **Eq. (1) (`eq:QFTproductstate`)**: every `n`-qubit Fourier basis state `|k̂⟩` factors as an
`n`-qubit product state
`|k̂⟩ = ⨂_{ℓ=1}^n (|0⟩ + exp(2πi k / 2^ℓ) |1⟩) / √2`. -/
theorem fourierBasis_eq_productState (n : ℕ) (k : ZMod (2 ^ n)) (b : Fin n → Bool) :
    (fourierBasis n k).ofLp (bitsEquivZMod n b) =
      ∏ l : Fin n,
        (if b l then Complex.exp (2 * π * Complex.I * k.val / (2 ^ (l.val + 1) : ℕ)) else 1) /
          Real.sqrt 2 := by
  rw [fourierBasis_apply, bitsEquivZMod_val]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt : ((Real.sqrt 2 : ℂ) ^ n) = (Real.sqrt (2 ^ n : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    clear k b
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_ofNat]
  rw [hsqrt]
  congr 1
  have hprod_ite :
      (∏ l : Fin n,
          if b l then Complex.exp (2 * π * Complex.I * k.val / (2 ^ (l.val + 1) : ℕ)) else 1) =
        ∏ l : Fin n,
          Complex.exp
            (if b l then 2 * π * Complex.I * k.val / (2 ^ (l.val + 1) : ℕ) else 0) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases b l <;> simp
  rw [hprod_ite, ← Complex.exp_sum]
  congr 1
  unfold bitsToNat
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases b l
  · simp
  · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℂ) ^ (n - 1 - l.val) * (2 : ℂ) ^ (l.val + 1) = (2 : ℂ) ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hne1 : (2 : ℂ) ^ n ≠ 0 := by positivity
    have hne2 : (2 : ℂ) ^ (l.val + 1) ≠ 0 := by positivity
    field_simp [hne1, hne2]
    rw [mul_right_comm, hpow, mul_comm]

/-! ### Phase states and controlled-unitary preparation (Eq. (2)–(3)) -/

/-- The `n`-qubit phase-estimation register state `N^{-1/2} ∑_j exp(2πi j θ) |j⟩` (Eq. (3)). -/
noncomputable def phaseState (n : ℕ) (θ : ℝ) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  WithLp.toLp 2 fun j ↦
    Complex.exp (2 * π * Complex.I * j.val * θ) / Real.sqrt (2 ^ n : ℕ)

/-- Explicit coordinate formula for `phaseState`. -/
theorem phaseState_apply (n : ℕ) (θ : ℝ) (j : ZMod (2 ^ n)) :
    (phaseState n θ).ofLp j =
      Complex.exp (2 * π * Complex.I * j.val * θ) / Real.sqrt (2 ^ n : ℕ) := by
  rfl

/-- Every phase state `phaseState n θ` is a unit vector. -/
theorem norm_phaseState (n : ℕ) (θ : ℝ) : ‖phaseState n θ‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : ZMod (2 ^ n), ‖(phaseState n θ).ofLp j‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := fun j ↦ by
    rw [phaseState_apply, norm_div]
    have hexp : ‖Complex.exp (2 * π * Complex.I * j.val * θ)‖ = 1 := by
      have harg :
          2 * π * Complex.I * (j.val : ℂ) * (θ : ℂ) =
            ((2 * π * (j.val : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne')

/-- When `θ = k / 2^n` is an exact `n`-bit dyadic rational, `phaseState n θ` equals `|k̂⟩`. -/
theorem phaseState_eq_fourierBasis (n : ℕ) (k : ZMod (2 ^ n)) :
    phaseState n ((k.val : ℝ) / (2 ^ n : ℕ)) = fourierBasis n k := by
  ext j
  rw [phaseState_apply, fourierBasis_apply]
  congr 2
  push_cast
  ring

/-- Shifting the phase `θ` by `l / 2^n` acts as `|k̂⟩ ↦ |(k + l)̂⟩` on the Fourier basis. -/
theorem phaseState_add_eq_sum_fourierBasis (n : ℕ) (θ : ℝ) (l : ZMod (2 ^ n))
    (α : ZMod (2 ^ n) → ℂ) (hα : phaseState n θ = ∑ k, α k • fourierBasis n k) :
    phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ)) = ∑ k, α k • fourierBasis n (k + l) := by
  ext j
  have hj := congrFun (congrArg WithLp.ofLp hα) j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hj ⊢
  have hshift :
      (phaseState n (θ + (l.val : ℝ) / (2 ^ n : ℕ))).ofLp j =
        Complex.exp (2 * π * Complex.I * j.val * l.val / (2 ^ n : ℕ)) *
          (phaseState n θ).ofLp j := by
    rw [phaseState_apply, phaseState_apply, mul_div_assoc', ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hshift, hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierBasis_apply, fourierBasis_apply]
  have hmul :
      Complex.exp (2 * π * Complex.I * j.val * l.val / (2 ^ n : ℕ)) *
        Complex.exp (2 * π * Complex.I * j.val * k.val / (2 ^ n : ℕ)) =
        Complex.exp (2 * π * Complex.I * j.val * (k + l).val / (2 ^ n : ℕ)) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    let q : ℕ := (k.val + l.val) / 2 ^ n
    have hmod : (k.val + l.val : ℕ) = (k + l).val + 2 ^ n * q := by
      have h1 := (Nat.div_add_mod (k.val + l.val) (2 ^ n)).symm
      rw [ZMod.val_add]
      dsimp only [q]
      omega
    refine ⟨((j.val * q : ℕ) : ℤ), ?_⟩
    have hcast :
        ((k.val : ℂ) + (l.val : ℂ)) =
          ((k + l).val : ℂ) + (2 ^ n : ℕ) * (q : ℂ) := by
      exact_mod_cast hmod
    have hN : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
    field_simp [hN]
    rw [add_comm (l.val : ℂ), hcast]
    push_cast
    ring
  calc Complex.exp (2 * π * Complex.I * j.val * l.val / (2 ^ n : ℕ)) *
          (α k * (Complex.exp (2 * π * Complex.I * j.val * k.val / (2 ^ n : ℕ)) /
            Real.sqrt (2 ^ n : ℕ)))
      = α k * ((Complex.exp (2 * π * Complex.I * j.val * l.val / (2 ^ n : ℕ)) *
          Complex.exp (2 * π * Complex.I * j.val * k.val / (2 ^ n : ℕ))) /
            Real.sqrt (2 ^ n : ℕ)) := by
        ring
    _ = α k * (Complex.exp (2 * π * Complex.I * j.val * (k + l).val / (2 ^ n : ℕ)) /
          Real.sqrt (2 ^ n : ℕ)) := by
        rw [hmul]

/-- The controlled-`U` unitary `V = ∑_j |j⟩⟨j| ⊗ U^j` of Eq. (2) (`eq:VcontrolledU`). -/
noncomputable def controlledPowUnitary {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (U : unitaryGroup κ ℂ) : unitaryGroup (ZMod (2 ^ n) × κ) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then ((U ^ p.1.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) p.2 q.2
    else 0, by
    rw [mem_unitaryGroup_iff]
    ext ⟨j₁, a₁⟩ ⟨j₂, a₂⟩
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j₁ = j₂
    · subst hj
      have hsum :
          (∑ x : ZMod (2 ^ n), ∑ y : κ,
              (if j₁ = x then ((U ^ j₁.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) a₁ y else 0) *
                star (if j₁ = x then ((U ^ j₁.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) a₂ y
                  else 0)) =
            (((U ^ j₁.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) *
              star ((U ^ j₁.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ)) a₁ a₂ := by
        rw [Finset.sum_eq_single j₁]
        · simp only [↓reduceIte, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
        · intro x _ hxj
          simp [Ne.symm hxj]
        · intro h
          exact absurd (Finset.mem_univ j₁) h
      rw [hsum, mem_unitaryGroup_iff.mp (U ^ j₁.val).2, Matrix.one_apply]
      simp
    · rw [ite_eq_right (fun h ↦ hj h.1)]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hx : j₁ = x
      · subst hx
        simp [Ne.symm hj]
      · simp [hx]⟩

/-- **Eq. (2)–(3) (`eq:VcontrolledU`, `eq:Fourierstate`)**: applying `V = ∑_j |j⟩⟨j| ⊗ U^j` to
`(phaseState n λ) ⊗ |φ⟩`, where `U |φ⟩ = exp(2πi θ) |φ⟩`, produces
`(phaseState n (θ + λ)) ⊗ |φ⟩`. -/
theorem controlledPowUnitary_prodState {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (U : unitaryGroup κ ℂ) (φ : EuclideanSpace ℂ κ) (θ lam : ℝ)
    (hφ : unitaryEquiv U φ = Complex.exp (2 * π * Complex.I * θ) • φ) :
    unitaryEquiv (controlledPowUnitary n U) (prodState (phaseState n lam) φ) =
      prodState (phaseState n (θ + lam)) φ := by
  have hpow : ∀ m : ℕ,
      unitaryEquiv (U ^ m) φ = Complex.exp (2 * π * Complex.I * m * θ) • φ := by
    intro m
    induction m with
    | zero =>
      ext a
      simp
    | succ k ih =>
      have hstep :
          unitaryEquiv (U ^ (k + 1)) φ = unitaryEquiv U (unitaryEquiv (U ^ k) φ) := by
        ext a
        simp only [unitaryEquiv_apply, pow_succ', Submonoid.coe_mul, mulVec_mulVec]
      rw [hstep, ih, map_smul, hφ, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  ext ⟨j, a⟩
  rw [unitaryEquiv_apply, prodState_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum :
      (∑ x : ZMod (2 ^ n), ∑ y : κ,
          (controlledPowUnitary n U : Matrix _ _ ℂ) (j, a) (x, y) *
            (prodState (phaseState n lam) φ).ofLp (x, y)) =
        (phaseState n lam).ofLp j * (unitaryEquiv (U ^ j.val) φ).ofLp a := by
    rw [Finset.sum_eq_single j]
    · simp only [controlledPowUnitary, of_apply, ↓reduceIte, prodState_apply, unitaryEquiv_apply,
        mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    · intro x _ hxj
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp [controlledPowUnitary, Ne.symm hxj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, hpow j.val, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    phaseState_apply, phaseState_apply]
  dsimp only
  rw [div_mul_eq_mul_div, ← mul_assoc, ← Complex.exp_add, div_mul_eq_mul_div]
  congr 3
  push_cast
  ring

end FourierBasis

/-! ### Average infidelity and circular distance -/

section AvgInfidelity

/-- Pointwise infidelity `η_k = 1 - F(C(|k̂⟩⟨k̂|), F_N⁻¹|k̂⟩)` on the `k`-th Fourier basis state
(Section 2 and Section 3.2). -/
noncomputable def pointwiseInfidelity (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (k : ZMod (2 ^ n)) : ℝ :=
  infidelity (C (pureState (fourierBasis n k)))
    (pureState (unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k)))

/-- `η_k = 1 - ⟨k|C(|k̂⟩⟨k̂|)|k⟩ = 1 - Re((C(|k̂⟩⟨k̂|))_{k,k})`. -/
theorem pointwiseInfidelity_eq_one_sub_diag (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (k : ZMod (2 ^ n)) :
    pointwiseInfidelity n C k = 1 - (C (pureState (fourierBasis n k)) k k).re := by
  unfold pointwiseInfidelity infidelity
  rw [invQft_fourierBasis,
    fidelity_pureState_ket (C.map_posSemidef (posSemidef_pureState _)) k]

/-- `η_k = 1 - POVM.basis.densityProb (C(|k̂⟩⟨k̂|)) k`. -/
theorem pointwiseInfidelity_eq_one_sub_densityProb (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (k : ZMod (2 ^ n)) :
    pointwiseInfidelity n C k =
      1 - POVM.basis.densityProb (C (pureState (fourierBasis n k))) k := by
  rw [pointwiseInfidelity_eq_one_sub_diag n C k, POVM.densityProb_basis]

/-- Pointwise infidelity lies in `[0, 1]`. -/
theorem pointwiseInfidelity_nonneg (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (k : ZMod (2 ^ n)) :
    0 ≤ pointwiseInfidelity n C k := by
  unfold pointwiseInfidelity infidelity
  have hnorm : ‖unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k)‖ = 1 := by
    rw [invQft_fourierBasis, norm_ket]
  have h1 := fidelity_le_one
    (C.map_isDensityMatrix (isDensityMatrix_pureState (norm_fourierBasis n k)))
    (isDensityMatrix_pureState hnorm)
  linarith

/-- Pointwise infidelity is at most `1`. -/
theorem pointwiseInfidelity_le_one (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) (k : ZMod (2 ^ n)) :
    pointwiseInfidelity n C k ≤ 1 := by
  unfold pointwiseInfidelity infidelity
  have h0 := fidelity_nonneg (C (pureState (fourierBasis n k)))
    (pureState (unitaryEquiv (qft (2 ^ n))⁻¹ (fourierBasis n k)))
  linarith

/-- Average infidelity `η = E_k [1 - F(C(|k̂⟩⟨k̂|), F_N⁻¹|k̂⟩)]` of a channel `C` with respect to
`F_N⁻¹`, averaged uniformly over all `N = 2^n` Fourier basis states
(Theorem 1, `th:testQFTmixed`). -/
noncomputable def avgInfidelity (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : ZMod (2 ^ n), pointwiseInfidelity n C k

/-- Sum representation of `avgInfidelity n C`. -/
theorem avgInfidelity_eq_avg_pointwise (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    avgInfidelity n C = ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : ZMod (2 ^ n), pointwiseInfidelity n C k :=
  by rfl

/-- Average success probability `1 - η` equals the uniform average of computational-basis
probabilities `POVM.basis.densityProb (C(|k̂⟩⟨k̂|)) k`. -/
theorem one_sub_avgInfidelity_eq_avg_densityProb (n : ℕ)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    1 - avgInfidelity n C =
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ k : ZMod (2 ^ n), POVM.basis.densityProb (C (pureState (fourierBasis n k))) k := by
  rw [avgInfidelity_eq_avg_pointwise]
  have hterm : ∀ k : ZMod (2 ^ n),
      POVM.basis.densityProb (C (pureState (fourierBasis n k))) k =
        1 - pointwiseInfidelity n C k := fun k ↦ by
    rw [pointwiseInfidelity_eq_one_sub_densityProb]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne')]

/-- Average infidelity is nonnegative. -/
theorem avgInfidelity_nonneg (n : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    0 ≤ avgInfidelity n C :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ pointwiseInfidelity_nonneg n C k)

/-- Average infidelity is at most `1`. -/
theorem avgInfidelity_le_one (n : ℕ) (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) :
    avgInfidelity n C ≤ 1 := by
  unfold avgInfidelity
  calc ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : ZMod (2 ^ n), pointwiseInfidelity n C k
      ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ _k : ZMod (2 ^ n), (1 : ℝ) := by
        gcongr with k _
        exact pointwiseInfidelity_le_one n C k
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne')]

/-- The exact inverse QFT channel `F_N⁻¹` has zero average infidelity. -/
theorem avgInfidelity_invQft (n : ℕ) :
    avgInfidelity n (QuantumChannel.ofUnitary (qft (2 ^ n))⁻¹) = 0 := by
  unfold avgInfidelity
  have hzero : ∀ k : ZMod (2 ^ n),
      pointwiseInfidelity n (QuantumChannel.ofUnitary (qft (2 ^ n))⁻¹) k = 0 := fun k ↦ by
    rw [pointwiseInfidelity_eq_one_sub_diag, QuantumChannel.ofUnitary_pureState,
      invQft_fourierBasis, pureState_apply, ket_apply]
    simp
  simp [hzero]

end AvgInfidelity

section CircleDist

/-- Circular distance `|a - b| mod 1` on `ℝ / ℤ`, defined as `|a - b - round(a - b)|`. -/
noncomputable def circleDist (a b : ℝ) : ℝ :=
  |a - b - round (a - b)|

/-- Circular distance is nonnegative. -/
theorem circleDist_nonneg (a b : ℝ) : 0 ≤ circleDist a b :=
  abs_nonneg _

/-- Circular distance is at most `|a - b - z|` for every integer `z : ℤ`. -/
theorem circleDist_le_abs_sub_int (a b : ℝ) (z : ℤ) : circleDist a b ≤ |a - b - z| :=
  round_le (a - b) z

/-- Circular distance is invariant under integer shifts in either argument. -/
theorem circleDist_add_int_left (a b : ℝ) (z : ℤ) : circleDist (a + z) b = circleDist a b := by
  unfold circleDist
  have h1 : a + z - b = (a - b) + z := by ring
  rw [h1, round_add_intCast]
  push_cast
  ring_nf

/-- Circular distance is symmetric: `circleDist a b = circleDist b a`. -/
theorem circleDist_comm (a b : ℝ) : circleDist a b = circleDist b a := by
  refine le_antisymm ?_ ?_
  · calc circleDist a b
        ≤ |a - b - (-round (b - a) : ℤ)| := circleDist_le_abs_sub_int a b (-round (b - a))
      _ = |-(b - a - round (b - a))| := by push_cast; ring_nf
      _ = circleDist b a := abs_neg _
  · calc circleDist b a
        ≤ |b - a - (-round (a - b) : ℤ)| := circleDist_le_abs_sub_int b a (-round (a - b))
      _ = |-(a - b - round (a - b))| := by push_cast; ring_nf
      _ = circleDist a b := abs_neg _

/-- Triangle inequality for `circleDist`. -/
theorem circleDist_triangle (a b c : ℝ) : circleDist a c ≤ circleDist a b + circleDist b c := by
  calc circleDist a c
      ≤ |a - c - ((round (a - b) + round (b - c) : ℤ) : ℝ)| :=
        circleDist_le_abs_sub_int a c (round (a - b) + round (b - c))
    _ = |(a - b - round (a - b)) + (b - c - round (b - c))| := by
        push_cast; ring_nf
    _ ≤ |a - b - round (a - b)| + |b - c - round (b - c)| := abs_add_le _ _

/-- For `x ∈ [0, 1]`, `circleDist x 0 = min x (1 - x)`. -/
theorem circleDist_zero_eq_min {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    circleDist x 0 = min x (1 - x) := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    constructor
    · calc circleDist x 0 ≤ |x - 0 - (0 : ℤ)| := circleDist_le_abs_sub_int x 0 0
        _ = x := by simp [abs_of_nonneg hx0]
    · calc circleDist x 0 ≤ |x - 0 - (1 : ℤ)| := circleDist_le_abs_sub_int x 0 1
        _ = |-(1 - x)| := by push_cast; ring_nf
        _ = 1 - x := by rw [abs_neg, abs_of_nonneg (by linarith)]
  · unfold circleDist
    rw [sub_zero]
    set z : ℤ := round x
    rcases le_or_gt z 0 with hz | hz
    · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      have hmin : min x (1 - x) ≤ x := min_le_left _ _
      have habs : x ≤ |x - (z : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
    · have hz1 : (1 : ℤ) ≤ z := hz
      have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      have hmin : min x (1 - x) ≤ 1 - x := min_le_right _ _
      have habs : 1 - x ≤ |x - (z : ℝ)| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith

/-- For `a ∈ [0, 1/2]` and `b ∈ [0, 1]`, folding `b` into `[0, 1/2]` via `min b (1 - b)`
estimates `a` at least as closely as `circleDist a b` and `circleDist (1 - a) b`. -/
theorem abs_min_sub_le_circleDist {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |min b (1 - b) - a| ≤ circleDist a b ∧ |min b (1 - b) - a| ≤ circleDist (1 - a) b := by
  have ha_cd : circleDist a 0 = a := by
    rw [circleDist_zero_eq_min ha0 (by linarith), min_eq_left (by linarith)]
  have h1a_cd : circleDist (1 - a) 0 = a := by
    rw [circleDist_zero_eq_min (by linarith) (by linarith), show 1 - (1 - a) = a by ring,
      min_eq_right (by linarith)]
  have hb_cd : circleDist b 0 = min b (1 - b) := circleDist_zero_eq_min hb0 hb1
  constructor
  · have h1 := circleDist_triangle b a 0
    have h2 := circleDist_triangle a b 0
    rw [hb_cd, ha_cd, circleDist_comm b a] at h1
    rw [hb_cd, ha_cd] at h2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · have h1 := circleDist_triangle b (1 - a) 0
    have h2 := circleDist_triangle (1 - a) b 0
    rw [hb_cd, h1a_cd, circleDist_comm b (1 - a)] at h1
    rw [hb_cd, h1a_cd] at h2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩

end CircleDist

end Papers.arxiv_2109_10215
