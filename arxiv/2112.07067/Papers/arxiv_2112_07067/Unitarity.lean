module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Kevin Collins, Prachi
   Gupta, Christine M. Isborn, "Dynamic Learning of Correlation Potentials for a Time-Dependent
   Kohn-Sham System", arXiv:2112.07067 (v2), https://arxiv.org/abs/2112.07067. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2112_07067.Defs

/-!
# Symmetry, Unitarity, and Norm Conservation of Strang-Split Propagators

Formalizes the structural properties of the spatial discretization operators and the second-order
Strang-split time propagators for the 1D TDKS and 2D TDSE systems in
Bhat–Collins–Gupta–Isborn (`arXiv:2112.07067v2`, Section 2 and Appendix A.1–A.2).

## Main results

- `interactionMatrix_isSymm`, `discreteLaplacian_isSymm`, `kineticOperator_isSymm`:
  symmetry of the 1D soft-Coulomb interaction matrix $W$, fourth-order discrete Laplacian $\Delta$,
  and kinetic operator $\mathcal{K} = -\frac{1}{2}\Delta$.
- `discreteLaplacian2D_isSymm`, `kineticOperator2D_isSymm`:
  symmetry of the 2D Kronecker Laplacian $\Delta_2 = \Delta \otimes_K I + I \otimes_K \Delta$ and
  2D kinetic operator $\mathcal{K}_2 = -\frac{1}{2}\Delta_2$.
- `isHermitian_map_ofReal_of_isSymm`, `exp_neg_I_smul_isHermitian_mem_unitaryGroup`:
  Hermiticity of real symmetric matrices embedded into $\mathbb{C}$ and unitarity of
  $\exp(-i t H)$ for Hermitian $H$ and real $t$.
- `kineticPropagator_mem_unitaryGroup_of_isSymm`, `potentialPropagator_mem_unitaryGroup`,
  `strangMatrix_mem_unitaryGroup_of_isSymm`:
  unitarity of the kinetic half-step propagator $\mathcal{P}_{\mathcal{K}}$, diagonal potential
  propagator $\exp(-i V \Delta t)$, and Strang-split propagator
  $\mathcal{P}_{\mathcal{K}} \exp(-i V \Delta t) \mathcal{P}_{\mathcal{K}}$.
- `unitary_mulVec_sqNorm_eq`, `tdksPropagator_sqNorm_eq`, `tdksPropagator_totalDensity_eq`,
  `tdksTrajectory_sqNorm_conserved`, `schroPropagator_sqNorm_eq`:
  preservation of discrete $\ell^2$ norm and total electron charge under single-step and
  multi-step Strang propagation.

## Source correspondence

- `adjtdks.tex`, Section 2.
- `adjtdks.tex`, Appendix A.1.
- `adjtdks.tex`, Appendix A.2.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_07067

open scoped Matrix Kronecker

/-! ### Symmetry of Spatial Discretization Matrices -/

/-- The soft-Coulomb quadrature interaction matrix `W_{j,j'} = ((x_{j'} - x_j)^2 + 1)^{-1/2} Δx`
is real symmetric (`adjtdks.tex`, Appendix A.1). -/
theorem interactionMatrix_isSymm {J : ℕ} (Lmin dx : ℝ) :
    (interactionMatrix (J := J) Lmin dx).IsSymm := by
  refine Matrix.IsSymm.ext fun j j' ↦ ?_
  simp only [interactionMatrix_apply, softCoulombEE_def]
  have hsq : (spatialGrid Lmin dx j - spatialGrid Lmin dx j') ^ 2 =
      (spatialGrid Lmin dx j' - spatialGrid Lmin dx j) ^ 2 := by ring
  rw [hsq]

/-- The fourth-order finite-difference Laplacian matrix `Δ` with stencil
`(-1, 16, -30, 16, -1) / (12 Δx^2)` is real symmetric (`eqn:discreteLaplacian`). -/
theorem discreteLaplacian_isSymm (J : ℕ) (dx : ℝ) :
    (discreteLaplacian J dx).IsSymm := by
  refine Matrix.IsSymm.ext fun j j' ↦ ?_
  simp only [discreteLaplacian_def]
  have hd : (j' : ℤ) - (j : ℤ) = -((j : ℤ) - (j' : ℤ)) := by ring
  rw [hd]
  set d : ℤ := (j : ℤ) - (j' : ℤ)
  have hd0 : (-d = 0) ↔ (d = 0) := neg_eq_zero
  have hd1 : (-d = 1 ∨ -d = -1) ↔ (d = 1 ∨ d = -1) := by omega
  have hd2 : (-d = 2 ∨ -d = -2) ↔ (d = 2 ∨ d = -2) := by omega
  change (if -d = 0 then (-30 : ℝ)
      else if -d = 1 ∨ -d = -1 then (16 : ℝ)
      else if -d = 2 ∨ -d = -2 then (-1 : ℝ)
      else 0) / (12 * dx ^ 2) =
    (if d = 0 then (-30 : ℝ)
      else if d = 1 ∨ d = -1 then (16 : ℝ)
      else if d = 2 ∨ d = -2 then (-1 : ℝ)
      else 0) / (12 * dx ^ 2)
  simp only [hd0, hd1, hd2]

/-- The 1D spatially discretized kinetic operator `K = -(1/2) Δ` is real symmetric
(`adjtdks.tex`, Appendix A.1). -/
theorem kineticOperator_isSymm (J : ℕ) (dx : ℝ) :
    (kineticOperator J dx).IsSymm := by
  refine Matrix.IsSymm.ext fun j j' ↦ ?_
  simp only [kineticOperator_apply]
  rw [(discreteLaplacian_isSymm J dx).apply j j']

/-- The Kronecker product `A ⊗ₖ B` of two symmetric matrices over a commutative semiring is
symmetric. -/
theorem isSymm_kronecker {m n R : Type*} [CommSemiring R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  simp only [Matrix.kronecker_apply]
  rw [hA.apply i₁ j₁, hB.apply i₂ j₂]

/-- The 2D discrete Laplacian `Δ_2 = Δ ⊗_K I + I ⊗_K Δ` is real symmetric
(`adjtdks.tex`, Appendix A.2). -/
theorem discreteLaplacian2D_isSymm (J : ℕ) (dx : ℝ) :
    (discreteLaplacian2D J dx).IsSymm := by
  rw [discreteLaplacian2D_def]
  exact (isSymm_kronecker (discreteLaplacian_isSymm J dx) Matrix.isSymm_one).add
    (isSymm_kronecker Matrix.isSymm_one (discreteLaplacian_isSymm J dx))

/-- The 2D discrete kinetic operator `K_2 = -(1/2) Δ_2` is real symmetric
(`adjtdks.tex`, Appendix A.2). -/
theorem kineticOperator2D_isSymm (J : ℕ) (dx : ℝ) :
    (kineticOperator2D J dx).IsSymm := by
  rw [kineticOperator2D_def]
  exact (discreteLaplacian2D_isSymm J dx).smul (-(1 / 2 : ℝ))

/-! ### Hermiticity and Unitarity of Matrix Exponential Propagators -/

/-- Any real symmetric matrix viewed as a complex matrix via `Complex.ofReal` is Hermitian. -/
theorem isHermitian_map_ofReal_of_isSymm {ι : Type*} {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    (K.map Complex.ofReal).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hK.apply i j)

/-- For any Hermitian complex matrix `H` and real scalar `t`, the matrix exponential
`exp(-i t H)` belongs to the unitary group `U(ι)`. -/
theorem exp_neg_I_smul_isHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  set A : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H
  have hstar : star A = -A := by
    change Aᴴ = -A
    dsimp only [A]
    rw [Matrix.conjTranspose_smul, hH.eq]
    have hcoeff : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
      simp
    rw [hcoeff, neg_smul]
  have hcomm : Commute A (star A) := by
    change A * star A = star A * A
    rw [hstar, mul_neg, neg_mul]
  rw [Matrix.mem_unitaryGroup_iff]
  have hexp_star : star (NormedSpace.exp A) = NormedSpace.exp (star A) := by
    change (NormedSpace.exp A)ᴴ = NormedSpace.exp Aᴴ
    exact (Matrix.exp_conjTranspose A).symm
  rw [hexp_star, ← Matrix.exp_add_of_commute A (star A) hcomm, hstar, add_neg_cancel,
    NormedSpace.exp_zero]

/-- For any real symmetric matrix `K` and time step `Δt`, the kinetic half-step propagator
`P_K = exp(-i K Δt / 2)` is unitary. -/
theorem kineticPropagator_mem_unitaryGroup_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.IsSymm) (dt : ℝ) :
    kineticPropagator K dt ∈ Matrix.unitaryGroup ι ℂ := by
  rw [kineticPropagator_def]
  have hcast : ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • K.map Complex.ofReal) =
      (-Complex.I * (dt / 2 : ℝ)) • K.map Complex.ofReal := by
    push_cast
    rfl
  rw [← hcast]
  exact exp_neg_I_smul_isHermitian_mem_unitaryGroup
    (isHermitian_map_ofReal_of_isSymm hK) (dt / 2)

/-- The 1D TDKS kinetic half-step propagator `exp(-i K Δt / 2)` is unitary (`eqn:tdksDISC2`). -/
theorem kineticPropagator_1D_mem_unitaryGroup (J : ℕ) (dx dt : ℝ) :
    kineticPropagator (kineticOperator J dx) dt ∈ Matrix.unitaryGroup (Fin (J + 1)) ℂ :=
  kineticPropagator_mem_unitaryGroup_of_isSymm (kineticOperator_isSymm J dx) dt

/-- The 2D TDSE kinetic half-step propagator `exp(-i K_2 Δt / 2)` is unitary (`eqn:schroprop`). -/
theorem kineticPropagator_2D_mem_unitaryGroup (J : ℕ) (dx dt : ℝ) :
    kineticPropagator (kineticOperator2D J dx) dt ∈
      Matrix.unitaryGroup (Fin (J + 1) × Fin (J + 1)) ℂ :=
  kineticPropagator_mem_unitaryGroup_of_isSymm (kineticOperator2D_isSymm J dx) dt

/-- The diagonal potential propagator `exp(-i V Δt)` equals the diagonal matrix with entries
`exp(-i Δt v_q)` (`adjtdks.tex`, Appendix A.1–A.2). -/
theorem potentialPropagator_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (dt : ℝ) :
    potentialPropagator v dt =
      Matrix.diagonal fun q ↦ NormedSpace.exp (-Complex.I * (dt : ℂ) * (v q : ℂ)) := by
  rw [potentialPropagator_def]
  have hdiag : ((-Complex.I * (dt : ℂ)) • Matrix.diagonal fun q ↦ (v q : ℂ)) =
      Matrix.diagonal fun q ↦ -Complex.I * (dt : ℂ) * (v q : ℂ) := by
    ext q q'
    by_cases h : q = q' <;> simp [h, mul_assoc]
  rw [hdiag, Matrix.exp_diagonal]
  ext q q'
  simp [Pi.exp_def]

/-- For any real potential vector `v` and time step `Δt`, the diagonal potential propagator
`exp(-i V Δt)` is unitary. -/
theorem potentialPropagator_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (dt : ℝ) :
    potentialPropagator v dt ∈ Matrix.unitaryGroup ι ℂ := by
  rw [potentialPropagator_def]
  have hH : (Matrix.diagonal fun q ↦ (v q : ℂ)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  exact exp_neg_I_smul_isHermitian_mem_unitaryGroup hH dt

/-- For any real symmetric kinetic matrix `K`, real potential `v`, and time step `Δt`, the
second-order Strang splitting matrix `P_K exp(-i V Δt) P_K` is unitary. -/
theorem strangMatrix_mem_unitaryGroup_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.IsSymm) (v : ι → ℝ) (dt : ℝ) :
    strangMatrix K v dt ∈ Matrix.unitaryGroup ι ℂ := by
  rw [strangMatrix_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (kineticPropagator_mem_unitaryGroup_of_isSymm hK dt)
      (potentialPropagator_mem_unitaryGroup v dt))
    (kineticPropagator_mem_unitaryGroup_of_isSymm hK dt)

/-- The 1D TDKS Strang propagator matrix is unitary at every state and correlation potential
(`eqn:tdksDISC2`). -/
theorem tdksStrangMatrix_mem_unitaryGroup {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    strangMatrix (kineticOperator J dx) (effectivePotentialVec Lmin dx w φ vC) dt ∈
      Matrix.unitaryGroup (Fin (J + 1)) ℂ :=
  strangMatrix_mem_unitaryGroup_of_isSymm (kineticOperator_isSymm J dx) _ dt

/-- The 2D TDSE Strang propagator matrix is unitary (`eqn:schroprop`). -/
theorem schroStrangMatrix_mem_unitaryGroup (J : ℕ) (dx dt : ℝ)
    (v2 : Fin (J + 1) × Fin (J + 1) → ℝ) :
    strangMatrix (kineticOperator2D J dx) v2 dt ∈
      Matrix.unitaryGroup (Fin (J + 1) × Fin (J + 1)) ℂ :=
  strangMatrix_mem_unitaryGroup_of_isSymm (kineticOperator2D_isSymm J dx) v2 dt

/-! ### Norm and Electron Charge Conservation -/

private theorem sum_normSq_eq_re_star_dotProduct {ι : Type*} [Fintype ι] (φ : ι → ℂ) :
    ∑ j : ι, Complex.normSq (φ j) = (star φ ⬝ᵥ φ).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multiplication by any unitary matrix `U ∈ U(ι)` preserves the discrete squared `ℓ^2` norm
`∑_j |φ_j|^2`. -/
theorem unitary_mulVec_sqNorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (φ : ι → ℂ) :
    ∑ j : ι, Complex.normSq ((U *ᵥ φ) j) = ∑ j : ι, Complex.normSq (φ j) := by
  rw [sum_normSq_eq_re_star_dotProduct, sum_normSq_eq_re_star_dotProduct]
  have hstar : star (U *ᵥ φ) = star φ ᵥ* star U := by
    ext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.vecMul_one]

/-- One step of the 1D TDKS Strang propagator preserves the discrete squared `ℓ^2` norm
`∑_j |φ_j|^2` (`eqn:tdksDISC2`). -/
theorem tdksPropagator_sqNorm_eq {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    ∑ j : Fin (J + 1), Complex.normSq (tdksPropagator Lmin dx dt w φ vC j) =
      ∑ j : Fin (J + 1), Complex.normSq (φ j) := by
  rw [tdksPropagator_def]
  exact unitary_mulVec_sqNorm_eq (tdksStrangMatrix_mem_unitaryGroup Lmin dx dt w φ vC) φ

/-- One step of the 1D TDKS Strang propagator preserves the total discrete electron charge
`∑_j n_j = ∑_j 2 |φ_j|^2` (`eqn:tdksDISC2`). -/
theorem tdksPropagator_totalDensity_eq {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    ∑ j : Fin (J + 1), discreteElectronDensity (tdksPropagator Lmin dx dt w φ vC) j =
      ∑ j : Fin (J + 1), discreteElectronDensity φ j := by
  simp only [discreteElectronDensity_def, ← Finset.mul_sum]
  rw [tdksPropagator_sqNorm_eq]

/-- One step of the two-step memory TDKS Strang propagator preserves the discrete squared `ℓ^2`
norm `∑_j |φ_j|^2` (`eqn:vcmemorymodel2`, `eqn:tdksDISC2`). -/
theorem tdksMemoryPropagator_sqNorm_eq {J : ℕ} {Θ : Type*} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℂ) → (Fin (J + 1) → ℂ) → Θ → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Θ) :
    ∑ j : Fin (J + 1), Complex.normSq (tdksMemoryPropagator Lmin dx dt w vCModel φ φ' θ j) =
      ∑ j : Fin (J + 1), Complex.normSq (φ j) := by
  rw [tdksMemoryPropagator_def]
  exact tdksPropagator_sqNorm_eq Lmin dx dt w φ (vCModel φ φ' θ)

/-- One step of the two-step memory TDKS Strang propagator preserves total discrete electron
charge `∑_j n_j`. -/
theorem tdksMemoryPropagator_totalDensity_eq {J : ℕ} {Θ : Type*} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℂ) → (Fin (J + 1) → ℂ) → Θ → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Θ) :
    ∑ j : Fin (J + 1),
        discreteElectronDensity (tdksMemoryPropagator Lmin dx dt w vCModel φ φ' θ) j =
      ∑ j : Fin (J + 1), discreteElectronDensity φ j := by
  rw [tdksMemoryPropagator_def]
  exact tdksPropagator_totalDensity_eq Lmin dx dt w φ (vCModel φ φ' θ)

/-- Along any discrete-time 1D TDKS trajectory `φ_{k+1} = F_{Δt}(φ_k, v^C_k)`, the squared
`ℓ^2` norm `∑_j |φ_{k,j}|^2` is conserved at every time step `k ≤ K` (`eqn:tdksDISC2`). -/
theorem tdksTrajectory_sqNorm_conserved {J K : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : ℕ → Fin (J + 1) → ℂ) (vC : ℕ → Fin (J + 1) → ℝ)
    (hstep : ∀ k < K, φ (k + 1) = tdksPropagator Lmin dx dt w (φ k) (vC k)) :
    ∀ k ≤ K, ∑ j : Fin (J + 1), Complex.normSq (φ k j) =
      ∑ j : Fin (J + 1), Complex.normSq (φ 0 j) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < K := Nat.lt_of_succ_le hk
    rw [hstep k hklt, tdksPropagator_sqNorm_eq, ih (Nat.le_of_lt hklt)]

/-- Along any discrete-time 1D TDKS trajectory `φ_{k+1} = F_{Δt}(φ_k, v^C_k)`, the total
discrete electron charge `∑_j n_{k,j}` is conserved at every time step `k ≤ K`. -/
theorem tdksTrajectory_totalDensity_conserved {J K : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : ℕ → Fin (J + 1) → ℂ) (vC : ℕ → Fin (J + 1) → ℝ)
    (hstep : ∀ k < K, φ (k + 1) = tdksPropagator Lmin dx dt w (φ k) (vC k)) :
    ∀ k ≤ K, ∑ j : Fin (J + 1), discreteElectronDensity (φ k) j =
      ∑ j : Fin (J + 1), discreteElectronDensity (φ 0) j := by
  intro k hk
  simp only [discreteElectronDensity_def, ← Finset.mul_sum]
  rw [tdksTrajectory_sqNorm_conserved Lmin dx dt w φ vC hstep k hk]

/-- One step of the 2D TDSE Kronecker Strang propagator `P_{K_2} exp(-i V Δt) P_{K_2}` preserves
the discrete squared `ℓ^2` norm `∑_{j_1, j_2} |ψ_{j_1, j_2}|^2` (`eqn:schroprop`). -/
theorem schroPropagator_sqNorm_eq (J : ℕ) (dx dt : ℝ)
    (v2 : Fin (J + 1) × Fin (J + 1) → ℝ)
    (ψ : Fin (J + 1) × Fin (J + 1) → ℂ) :
    ∑ p : Fin (J + 1) × Fin (J + 1),
        Complex.normSq ((strangMatrix (kineticOperator2D J dx) v2 dt *ᵥ ψ) p) =
      ∑ p : Fin (J + 1) × Fin (J + 1), Complex.normSq (ψ p) :=
  unitary_mulVec_sqNorm_eq (schroStrangMatrix_mem_unitaryGroup J dx dt v2) ψ

/-- Along any discrete-time 2D TDSE trajectory `ψ_{k+1} = P_{K_2} exp(-i V_k Δt) P_{K_2} ψ_k`,
the discrete squared `ℓ^2` norm is conserved at every time step `k ≤ K` (`eqn:schroprop`). -/
theorem schroTrajectory_sqNorm_conserved {J K : ℕ} (dx dt : ℝ)
    (ψ : ℕ → Fin (J + 1) × Fin (J + 1) → ℂ)
    (v2 : ℕ → Fin (J + 1) × Fin (J + 1) → ℝ)
    (hstep : ∀ k < K,
      ψ (k + 1) = strangMatrix (kineticOperator2D J dx) (v2 k) dt *ᵥ ψ k) :
    ∀ k ≤ K,
      ∑ p : Fin (J + 1) × Fin (J + 1), Complex.normSq (ψ k p) =
        ∑ p : Fin (J + 1) × Fin (J + 1), Complex.normSq (ψ 0 p) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < K := Nat.lt_of_succ_le hk
    rw [hstep k hklt, schroPropagator_sqNorm_eq, ih (Nat.le_of_lt hklt)]

end Papers.arxiv_2112_07067
