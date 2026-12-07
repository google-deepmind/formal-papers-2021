module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Conditional
   Distributions for Quantum Systems", arXiv:2102.01529 (v3), https://arxiv.org/abs/2102.01529,
   DOI: https://doi.org/10.4204/EPTCS.343.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import «Papers».arxiv_2102_01529.MatrixCategory
public import «Papers».arxiv_2102_01529.MatrixConditionals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Positive Quantum Conditionals and Conditional Domains

This module formalizes Section 5 of Arthur J. Parzygnat, *Conditional Distributions for Quantum
Systems* (`arXiv:2102.01529v3`).

## Main declarations

* `commutantSubalgebra`, `conditionalDomainRight`, `conditionalDomainLeft` — commutant
  $*$-subalgebras $\mathcal{A}_{\rho^c}, \mathcal{B}_{\sigma^c}$ and conditional domains
  $\mathcal{B}_\nu, \mathcal{A}_\nu$ as concrete `OperatorSubsystem`s (Definition 5.5, Lemma 5.8).
* `modularUnitary`, `modularUnitary_spectral_exp`, `modularUnitary_zero`, `modularUnitary_add`,
  `modularUnitary_mem_unitaryGroup` — Tomita–Takesaki modular group unitaries $\rho^{it}$
  (Lemma 5.1(iv)).
* `matrixConditionalYLin_isStarPreservingMap_iff`, `matrixConditionalXLin_isStarPreservingMap_iff`,
  `lemma5_1_necessaryConditionalY`, `lemma5_1_necessaryConditionalX` — four equivalent
  characterizations for a quantum conditional to be $*$-preserving: existence of a
  $*$-preserving conditional, commutation $[\rho, \mathrm{Tr}_{\mathcal{B}}(\nu(\mathds{1}_m
  \otimes B))] = 0$, commutation on matrix units $E_{kl}^{(n)}$, and invariance under the
  modular group $\mathrm{Ad}_{\rho^{it}} \circ F = F$ (Lemma 5.1).
* `thm5_3_starPreserving_iff_positiveY`, `thm5_3_starPreserving_iff_positiveX`,
  `thm5_3_exists_positiveConditionalY_iff`, `thm5_3_exists_positiveConditionalX_iff` — a quantum
  conditional is positive if and only if it is $*$-preserving (Theorem 5.3, proved via Eq. 5.4).
* `acausalConditionalLin`, `acausalBeliefPropLin`, `adjointMap_acausalConditionalLin`,
  `matrixConditionalYLin_eq_acausalConditionalLin_of_mem_domain`,
  `adjointMap_matrixConditionalYLin_eq_acausalBeliefPropLin_of_mem_commutant` — Leifer–Spekkens
  acausal conditional and belief propagation maps and agreement on conditional domains and
  commutants (Footnote 12).
* `cor5_13_restriction_positive_unital`, `cor5_13_hsAdjoint_positive_tracePreserving` —
  positivity and unitality of restricted conditionals on conditional domains (Heisenberg picture)
  and positivity and trace-preservation of restricted duals on commutants (Schrödinger picture)
  (Corollary 5.13).
* `mem_conditionalDomainRight_iff_starPreserving`, `mem_conditionalDomainLeft_iff_starPreserving`,
  `conditionalDomainRight_maximal_of_isPositive`, `conditionalDomainLeft_maximal_of_isPositive` —
  pointwise $*$-preservation characterizations and maximality of $\mathcal{B}_\nu$ and
  $\mathcal{A}_\nu$ as the largest operator subsystems on which $F$ and $G$ are positive
  (Section 5).
* `sec5_positiveConditionals_witness` — concrete non-degenerate `Fin 2 × Fin 2` witness with
  non-scalar positive-definite marginals, non-trivial modular group, and proper left conditional
  domain.
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory MatrixAlgOpObj
open scoped ComplexOrder Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator

universe u

/-! ### Commutants and Conditional Domains (Definition 5.5 and Lemma 5.8) -/

/-- Commutant $*$-subalgebra $\mathcal{A}_{\rho^c} := \{A \in \mathcal{A} : [\rho, A] = 0\}$
of a Hermitian matrix $\rho$ (Definition 5.5, Eq. 5.6). -/
def commutantSubalgebra {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) :
    StarSubalgebra ℂ (Matrix m m ℂ) where
  carrier := {A : Matrix m m ℂ | ρ * A = A * ρ}
  mul_mem' {A B} hA hB := by
    change ρ * (A * B) = A * B * ρ
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    change ρ * (A + B) = (A + B) * ρ
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
  zero_mem' := by simp
  algebraMap_mem' c := by
    change ρ * algebraMap ℂ (Matrix m m ℂ) c = algebraMap ℂ (Matrix m m ℂ) c * ρ
    rw [Algebra.commutes]
  star_mem' {A} hA := by
    change ρ * Aᴴ = Aᴴ * ρ
    calc
      ρ * Aᴴ = (A * ρᴴ)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (A * ρ)ᴴ := by rw [hρ.eq]
      _ = (ρ * A)ᴴ := by rw [hA]
      _ = Aᴴ * ρᴴ := Matrix.conjTranspose_mul _ _
      _ = Aᴴ * ρ := by rw [hρ.eq]

@[simp]
theorem mem_commutantSubalgebra {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} {hρ : ρ.IsHermitian} {A : Matrix m m ℂ} :
    A ∈ commutantSubalgebra ρ hρ ↔ ρ * A = A * ρ :=
  Iff.rfl

/-- The commutant $*$-subalgebra $\mathcal{A}_{\rho^c}$ is closed in $\mathcal{M}_m(\mathbb{C})$,
so it forms a finite-dimensional unital $C^*$-subalgebra (Definition 5.5, Corollary 5.13). -/
theorem isClosed_commutantSubalgebra {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) :
    IsClosed (commutantSubalgebra ρ hρ : Set (Matrix m m ℂ)) :=
  isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

/-- Conditional domain $\mathcal{B}_\nu := \{B \in \mathcal{B} :
\mathrm{Tr}_{\mathcal{B}}(\nu(\mathds{1}_m \otimes B)) \in \mathcal{A}_{\rho^c}\}$ as a
concrete unital operator system inside $\mathcal{M}_n(\mathbb{C})$ (Definition 5.5, Eq. 5.7,
Lemma 5.8). -/
def conditionalDomainRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian)
    (hρ_marg : Matrix.partialTraceRight ν = ρ) :
    OperatorSubsystem (Matrix n n ℂ) where
  carrier :=
    { carrier := {B : Matrix n n ℂ |
        Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) ∈ commutantSubalgebra ρ hρ}
      add_mem' {B₁ B₂} h₁ h₂ := by
        simp only [Set.mem_ofPred_eq, Matrix.kronecker_add, Matrix.mul_add,
          Matrix.partialTraceRight_add]
        exact (commutantSubalgebra ρ hρ).add_mem h₁ h₂
      zero_mem' := by simp
      smul_mem' c {B} hB := by
        simp only [Set.mem_ofPred_eq, Matrix.kronecker_smul, Matrix.mul_smul,
          Matrix.partialTraceRight_smul]
        exact Subalgebra.smul_mem (commutantSubalgebra ρ hρ).toSubalgebra hB c }
  one_mem' := by
    change Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))) ∈
      commutantSubalgebra ρ hρ
    rw [one_kronecker_one, mul_one, hρ_marg]
    rfl
  star_mem' {B} hB := by
    change Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ Bᴴ)) ∈ commutantSubalgebra ρ hρ
    have h1B : ((1 : Matrix m m ℂ) ⊗ₖ Bᴴ) = ((1 : Matrix m m ℂ) ⊗ₖ B)ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hconj : Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ Bᴴ)) =
        (Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)))ᴴ := by
      calc
        Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ Bᴴ)) =
            Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν)ᴴ := by
          rw [Matrix.conjTranspose_mul, hν.eq, h1B]
        _ = (Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν))ᴴ :=
          Matrix.partialTraceRight_conjTranspose _
        _ = (Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)))ᴴ := by
          rw [← partialTraceRight_mul_one_kronecker_eq]
    rw [hconj]
    exact (commutantSubalgebra ρ hρ).star_mem' hB

@[simp]
theorem mem_conditionalDomainRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} {hν : ν.IsHermitian}
    {ρ : Matrix m m ℂ} {hρ : ρ.IsHermitian} {hρ_marg : Matrix.partialTraceRight ν = ρ}
    {B : Matrix n n ℂ} :
    B ∈ conditionalDomainRight ν hν ρ hρ hρ_marg ↔
      ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) =
        Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) * ρ :=
  Iff.rfl

/-- Conditional domain $\mathcal{A}_\nu := \{A \in \mathcal{A} :
\mathrm{Tr}_{\mathcal{A}}((A \otimes \mathds{1}_n)\nu) \in \mathcal{B}_{\sigma^c}\}$ as a
concrete unital operator system inside $\mathcal{M}_m(\mathbb{C})$ (Definition 5.5, Eq. 5.7,
Lemma 5.8). -/
def conditionalDomainLeft {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian)
    (hσ_marg : Matrix.partialTraceLeft ν = σ) :
    OperatorSubsystem (Matrix m m ℂ) where
  carrier :=
    { carrier := {A : Matrix m m ℂ |
        Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν) ∈ commutantSubalgebra σ hσ}
      add_mem' {A₁ A₂} h₁ h₂ := by
        simp only [Set.mem_ofPred_eq, Matrix.add_kronecker, Matrix.add_mul,
          Matrix.partialTraceLeft_add]
        exact (commutantSubalgebra σ hσ).add_mem h₁ h₂
      zero_mem' := by simp
      smul_mem' c {A} hA := by
        simp only [Set.mem_ofPred_eq, Matrix.smul_kronecker, Matrix.smul_mul,
          Matrix.partialTraceLeft_smul]
        exact Subalgebra.smul_mem (commutantSubalgebra σ hσ).toSubalgebra hA c }
  one_mem' := by
    change Matrix.partialTraceLeft (((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * ν) ∈
      commutantSubalgebra σ hσ
    rw [one_kronecker_one, one_mul, hσ_marg]
    rfl
  star_mem' {A} hA := by
    change Matrix.partialTraceLeft ((Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) * ν) ∈ commutantSubalgebra σ hσ
    have hA1 : (Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) = (A ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hconj : Matrix.partialTraceLeft ((Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) * ν) =
        (Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν))ᴴ := by
      calc
        Matrix.partialTraceLeft ((Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) * ν) =
            Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ)))ᴴ := by
          rw [Matrix.conjTranspose_mul, hν.eq, hA1]
        _ = (Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))))ᴴ :=
          Matrix.partialTraceLeft_conjTranspose _
        _ = (Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν))ᴴ := by
          rw [partialTraceLeft_mul_kronecker_one_eq]
    rw [hconj]
    exact (commutantSubalgebra σ hσ).star_mem' hA

@[simp]
theorem mem_conditionalDomainLeft {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} {hν : ν.IsHermitian}
    {σ : Matrix n n ℂ} {hσ : σ.IsHermitian} {hσ_marg : Matrix.partialTraceLeft ν = σ}
    {A : Matrix m m ℂ} :
    A ∈ conditionalDomainLeft ν hν σ hσ hσ_marg ↔
      σ * Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν) =
        Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν) * σ :=
  Iff.rfl

/-! ### Modular Group Unitaries and Lemma 5.1 -/

/-- Tomita–Takesaki modular unitary $\rho^{it} := \cos(t \log \rho) + i \sin(t \log \rho)$
for a Hermitian matrix $\rho$ (Lemma 5.1(iv)). -/
noncomputable def modularUnitary {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (t : ℝ) : Matrix m m ℂ :=
  cfc (fun x : ℝ => Real.cos (t * Real.log x)) ρ +
    Complex.I • cfc (fun x : ℝ => Real.sin (t * Real.log x)) ρ

private theorem modularUnitary_spectral_cos_sin {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (t : ℝ) :
    let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
    modularUnitary ρ t =
      U * Matrix.diagonal (fun k =>
        (Real.cos (t * Real.log (hρ.eigenvalues k)) : ℂ) +
          Complex.I * (Real.sin (t * Real.log (hρ.eigenvalues k)) : ℂ)) * Uᴴ := by
  intro U
  have hUstar : (star hρ.eigenvectorUnitary : Matrix m m ℂ) = Uᴴ := rfl
  simp only [modularUnitary, hρ.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Function.comp_def, hUstar]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change U a k * (Real.cos (t * Real.log (hρ.eigenvalues k)) : ℂ) * Uᴴ k b +
      Complex.I * (U a k * (Real.sin (t * Real.log (hρ.eigenvalues k)) : ℂ) * Uᴴ k b) =
    U a k * ((Real.cos (t * Real.log (hρ.eigenvalues k)) : ℂ) +
      Complex.I * (Real.sin (t * Real.log (hρ.eigenvalues k)) : ℂ)) * Uᴴ k b
  ring

/-- Spectral exponential representation of the Tomita–Takesaki modular group unitary
$\rho^{it} = U \mathrm{diag}(e^{i t \log \lambda_k}) U^{\dagger}$ for positive definite
$\rho$ (Lemma 5.1(iv)). -/
theorem modularUnitary_spectral_exp {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) (t : ℝ) :
    let hρ := hρ_pos.isHermitian
    let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
    modularUnitary ρ t =
      U * Matrix.diagonal (fun k =>
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (hρ.eigenvalues k) : ℂ))) * Uᴴ := by
  intro hρ U
  rw [modularUnitary_spectral_cos_sin hρ t]
  refine congrArg (fun D => U * D * Uᴴ) (congrArg Matrix.diagonal (funext fun k => ?_))
  have harg : Complex.I * (t : ℂ) * (Real.log (hρ.eigenvalues k) : ℂ) =
      ((t * Real.log (hρ.eigenvalues k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ Complex.I]

/-- Identity property $\rho^{i \cdot 0} = \mathds{1}$ of the modular unitary group
(Lemma 5.1(iv)). -/
theorem modularUnitary_zero {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    modularUnitary ρ 0 = 1 := by
  have hcos : cfc (fun x : ℝ => Real.cos (0 * Real.log x)) ρ = 1 := by
    rw [cfc_congr (g := fun _ : ℝ => (1 : ℝ)) (fun x _ => by simp), cfc_const_one ℝ ρ]
  have hsin : cfc (fun x : ℝ => Real.sin (0 * Real.log x)) ρ = 0 := by
    rw [cfc_congr (g := (0 : ℝ → ℝ)) (fun x _ => by simp), cfc_zero ℝ ρ]
  rw [modularUnitary, hcos, hsin, smul_zero, add_zero]

/-- One-parameter group homomorphism property $\rho^{i(s + t)} = \rho^{is} \rho^{it}$
(Lemma 5.1(iv)). -/
theorem modularUnitary_add {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (s t : ℝ) :
    modularUnitary ρ (s + t) = modularUnitary ρ s * modularUnitary ρ t := by
  rw [modularUnitary_spectral_cos_sin hρ (s + t),
    modularUnitary_spectral_cos_sin hρ s, modularUnitary_spectral_cos_sin hρ t]
  let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
  have hstar_U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hdiag :
      Matrix.diagonal (fun k =>
        (Real.cos ((s + t) * Real.log (hρ.eigenvalues k)) : ℂ) +
          Complex.I * (Real.sin ((s + t) * Real.log (hρ.eigenvalues k)) : ℂ)) =
      Matrix.diagonal (fun k =>
        (Real.cos (s * Real.log (hρ.eigenvalues k)) : ℂ) +
          Complex.I * (Real.sin (s * Real.log (hρ.eigenvalues k)) : ℂ)) *
      Matrix.diagonal (fun k =>
        (Real.cos (t * Real.log (hρ.eigenvalues k)) : ℂ) +
          Complex.I * (Real.sin (t * Real.log (hρ.eigenvalues k)) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    have harg : (s + t) * Real.log (hρ.eigenvalues i) =
        s * Real.log (hρ.eigenvalues i) + t * Real.log (hρ.eigenvalues i) := add_mul _ _ _
    rw [harg, Real.cos_add, Real.sin_add]
    push_cast; ring_nf; rw [sq, Complex.I_mul_I]; ring
  rw [hdiag]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hstar_U, one_mul]

theorem modularUnitary_neg_eq_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (t : ℝ) :
    modularUnitary ρ (-t) = (modularUnitary ρ t)ᴴ := by
  rw [modularUnitary_spectral_cos_sin hρ (-t), modularUnitary_spectral_cos_sin hρ t]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, neg_mul, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg, star_add, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]

theorem modularUnitary_mul_neg {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (t : ℝ) :
    modularUnitary ρ t * modularUnitary ρ (-t) = 1 := by
  rw [← modularUnitary_add hρ t (-t), add_neg_cancel, modularUnitary_zero hρ]

/-- Unitarity $\rho^{it} \in \mathrm{U}(m)$ for any Hermitian matrix $\rho$ and $t \in \mathbb{R}$
(Lemma 5.1(iv)). -/
theorem modularUnitary_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (t : ℝ) :
    modularUnitary ρ t ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change modularUnitary ρ t * (modularUnitary ρ t)ᴴ = 1
  rw [← modularUnitary_neg_eq_conjTranspose hρ t, modularUnitary_mul_neg hρ t]

theorem modularUnitary_commute_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {ρ M : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hcomm : ρ * M = M * ρ) (t : ℝ) :
    modularUnitary ρ t * M = M * modularUnitary ρ t := by
  have hc := hρ.cfc_mul_eq_mul_cfc hρ hcomm (fun x : ℝ => Real.cos (t * Real.log x))
  have hs := hρ.cfc_mul_eq_mul_cfc hρ hcomm (fun x : ℝ => Real.sin (t * Real.log x))
  simp only [modularUnitary, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hc, hs]

theorem commute_of_modularUnitary_inv {m : Type*} [Fintype m] [DecidableEq m]
    {ρ M : Matrix m m ℂ} (hρ_pos : ρ.PosDef)
    (hmod : ∀ t : ℝ, Matrix.unitaryChannel (modularUnitary ρ t) M = M) :
    ρ * M = M * ρ := by
  have hρ : ρ.IsHermitian := hρ_pos.isHermitian
  let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hstar_U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  let M' : Matrix m m ℂ := Uᴴ * M * U
  have hdiag : ∀ i j : m, (hρ.eigenvalues i : ℂ) * M' i j = M' i j * (hρ.eigenvalues j : ℂ) := by
    intro i j
    by_cases hij : hρ.eigenvalues i = hρ.eigenvalues j
    · rw [hij, mul_comm]
    · have hi_pos : 0 < hρ.eigenvalues i := hρ_pos.eigenvalues_pos i
      have hj_pos : 0 < hρ.eigenvalues j := hρ_pos.eigenvalues_pos j
      have hlog_ne : Real.log (hρ.eigenvalues i) - Real.log (hρ.eigenvalues j) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (Real.log_injOn_pos hi_pos hj_pos h))
      let t₀ : ℝ := Real.pi / (2 * (Real.log (hρ.eigenvalues i) - Real.log (hρ.eigenvalues j)))
      have ht₀ : modularUnitary ρ t₀ * M * (modularUnitary ρ t₀)ᴴ = M := hmod t₀
      have hconj_spec : Uᴴ * (modularUnitary ρ t₀ * M * (modularUnitary ρ t₀)ᴴ) * U = M' := by
        rw [ht₀]
      rw [← modularUnitary_neg_eq_conjTranspose hρ t₀,
        modularUnitary_spectral_exp hρ_pos t₀,
        modularUnitary_spectral_exp hρ_pos (-t₀)] at hconj_spec
      have hentry := congrFun (congrFun hconj_spec i) j
      simp only [M', Matrix.mul_assoc] at hentry
      rw [← Matrix.mul_assoc Uᴴ U, hstar_U, one_mul, mul_one,
        Matrix.diagonal_mul, ← Matrix.mul_assoc M U, ← Matrix.mul_assoc Uᴴ (M * U),
        Matrix.mul_diagonal] at hentry
      have hprod :
          Complex.exp (Complex.I * (t₀ : ℂ) * (Real.log (hρ.eigenvalues i) : ℂ)) *
            Complex.exp (Complex.I * ((-t₀ : ℝ) : ℂ) * (Real.log (hρ.eigenvalues j) : ℂ)) =
          Complex.I := by
        rw [← Complex.exp_add]
        have hr : t₀ * Real.log (hρ.eigenvalues i) + (-t₀) * Real.log (hρ.eigenvalues j) =
            Real.pi / 2 := by
          dsimp only [t₀]; field_simp [hlog_ne]; ring
        have harg : Complex.I * (t₀ : ℂ) * (Real.log (hρ.eigenvalues i) : ℂ) +
            Complex.I * ((-t₀ : ℝ) : ℂ) * (Real.log (hρ.eigenvalues j) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          have hc := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hr
          push_cast at hc ⊢; linear_combination hc
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [← Matrix.mul_assoc Uᴴ M U, ← mul_assoc, mul_comm _ (M' i j), mul_assoc, hprod] at hentry
      have hM0 : M' i j = 0 := by
        have hI : (Complex.I - 1) * M' i j = 0 := by linear_combination hentry
        have hI_ne : Complex.I - (1 : ℂ) ≠ 0 := fun h0 => by
          have hre0 := congrArg Complex.re h0; simp at hre0
        exact (mul_eq_zero.mp hI).resolve_left hI_ne
      simp [hM0]
  have hdiag_mat : Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)) * M' =
      M' * Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)) := by
    ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hdiag i j]
  have hUstar : (star hρ.eigenvectorUnitary : Matrix m m ℂ) = Uᴴ := rfl
  have hρ_spec : ρ = U * Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, hUstar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.spectral_theorem
  calc
    ρ * M = U * (Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)) * M') * Uᴴ := by
      conv_lhs => rw [hρ_spec]
      dsimp only [M']; simp only [Matrix.mul_assoc]; rw [hU_mul, mul_one]
    _ = U * (M' * Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ))) * Uᴴ := by rw [hdiag_mat]
    _ = M * ρ := by
      conv_rhs => rw [hρ_spec]
      dsimp only [M']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU_mul, one_mul]

/-! ### Lemma 5.1 (Necessary and Sufficient Conditions for $F$ and $G$ to be $*$-Preserving) -/

private lemma inv_mul_eq_mul_inv_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {X M : Matrix n n ℂ} (hX : IsUnit X.det) (h : X * M = M * X) :
    X⁻¹ * M = M * X⁻¹ := by
  have h1 := congrArg (fun Y => X⁻¹ * Y * X⁻¹) h
  rw [← Matrix.mul_assoc X⁻¹ X M, Matrix.nonsing_inv_mul _ hX, one_mul,
    ← Matrix.mul_assoc X⁻¹ M X, Matrix.mul_assoc (X⁻¹ * M) X X⁻¹,
    Matrix.mul_nonsing_inv _ hX, mul_one] at h1
  exact h1.symm

private lemma mul_eq_of_inv_mul_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X M : Matrix n n ℂ} (hX : IsUnit X.det) (h : X⁻¹ * M = M * X⁻¹) :
    X * M = M * X := by
  have h1 := congrArg (fun Y => X * Y * X) h
  rw [← Matrix.mul_assoc X X⁻¹ M, Matrix.mul_nonsing_inv _ hX, one_mul,
    ← Matrix.mul_assoc X M X⁻¹, Matrix.mul_assoc (X * M) X⁻¹ X,
    Matrix.nonsing_inv_mul _ hX, mul_one] at h1
  exact h1.symm

/-- Direct linear-map equivalence: `matrixConditionalYLin ν ρ` is $*$-preserving iff
$[\rho, \mathrm{Tr}_{\mathcal{B}}(\nu(\mathds{1}_m \otimes B))] = 0$ for all $B$. -/
theorem matrixConditionalYLin_isStarPreservingMap_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) (hρ_inv : IsUnit ρ.det) :
    Matrix.IsStarPreservingMap (matrixConditionalYLin ν ρ) ↔
      ∀ B : Matrix n n ℂ,
        ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) =
          Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) * ρ := by
  let F := matrixConditionalYLin ν ρ
  have hFB_eq : ∀ B : Matrix n n ℂ,
      F B = Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) * ρ⁻¹ := by
    intro B
    change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹ = _
    rw [partialTraceRight_mul_one_kronecker_eq]
  have hFBdag_eq : ∀ B : Matrix n n ℂ,
      (F Bᴴ)ᴴ = ρ⁻¹ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) := by
    intro B
    rw [hFB_eq Bᴴ, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hρ.eq,
      ← Matrix.partialTraceRight_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, hν.eq, partialTraceRight_mul_one_kronecker_eq]
  rw [Matrix.isStarPreservingMap_iff]
  constructor
  · intro hstar B
    have h1 : F B = (F Bᴴ)ᴴ := by
      conv_lhs => rw [← Matrix.conjTranspose_conjTranspose B]
      rw [hstar Bᴴ]
    rw [hFB_eq B, hFBdag_eq B] at h1
    exact mul_eq_of_inv_mul_eq_mul_inv hρ_inv h1.symm
  · intro hcomm B
    rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_conjTranspose, hFB_eq B, hFBdag_eq B]
    exact inv_mul_eq_mul_inv_of_mul_eq hρ_inv (hcomm B)

/-- Direct linear-map equivalence: `matrixConditionalXLin ν σ` is $*$-preserving iff
$[\sigma, \mathrm{Tr}_{\mathcal{A}}(\nu(A \otimes \mathds{1}_n))] = 0$ for all $A$. -/
theorem matrixConditionalXLin_isStarPreservingMap_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (hσ_inv : IsUnit σ.det) :
    Matrix.IsStarPreservingMap (matrixConditionalXLin ν σ) ↔
      ∀ A : Matrix m m ℂ,
        σ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) =
          Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) * σ := by
  let G := matrixConditionalXLin ν σ
  have hGA_eq : ∀ A : Matrix m m ℂ,
      G A = σ⁻¹ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) := fun _ => rfl
  have hGAdag_eq : ∀ A : Matrix m m ℂ,
      (G Aᴴ)ᴴ = Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) * σ⁻¹ := by
    intro A
    rw [hGA_eq Aᴴ, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hσ.eq,
      ← Matrix.partialTraceLeft_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, hν.eq, partialTraceLeft_mul_kronecker_one_eq]
  rw [Matrix.isStarPreservingMap_iff]
  constructor
  · intro hstar A
    have h1 : G A = (G Aᴴ)ᴴ := by
      conv_lhs => rw [← Matrix.conjTranspose_conjTranspose A]
      rw [hstar Aᴴ]
    rw [hGA_eq A, hGAdag_eq A] at h1
    exact mul_eq_of_inv_mul_eq_mul_inv hσ_inv h1
  · intro hcomm A
    rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_conjTranspose, hGA_eq A, hGAdag_eq A]
    exact (inv_mul_eq_mul_inv_of_mul_eq hσ_inv (hcomm A)).symm

private lemma unitaryChannel_modularUnitary_mul_inv_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ρ M : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hρ_inv : IsUnit ρ.det)
    (hcomm : ρ * M = M * ρ) (t : ℝ) :
    Matrix.unitaryChannel (modularUnitary ρ t) (M * ρ⁻¹) = M * ρ⁻¹ := by
  have h1 := modularUnitary_commute_of_commute hρ hcomm t
  have hρ_inv_comm : ρ * ρ⁻¹ = ρ⁻¹ * ρ := by
    rw [Matrix.mul_nonsing_inv _ hρ_inv, Matrix.nonsing_inv_mul _ hρ_inv]
  have h2 := modularUnitary_commute_of_commute hρ hρ_inv_comm t
  simp only [Matrix.unitaryChannel_apply, ← modularUnitary_neg_eq_conjTranspose hρ t]
  calc
    modularUnitary ρ t * (M * ρ⁻¹) * modularUnitary ρ (-t) =
        (modularUnitary ρ t * M) * ρ⁻¹ * modularUnitary ρ (-t) := by
      simp only [Matrix.mul_assoc]
    _ = M * (modularUnitary ρ t * ρ⁻¹) * modularUnitary ρ (-t) := by
      rw [h1]; simp only [Matrix.mul_assoc]
    _ = M * ρ⁻¹ * (modularUnitary ρ t * modularUnitary ρ (-t)) := by
      rw [h2]; simp only [Matrix.mul_assoc]
    _ = M * ρ⁻¹ := by rw [modularUnitary_mul_neg hρ t, mul_one]

private lemma exists_conditionalY_prop_iff {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_tr : ν.trace = 1)
    (ρ : Matrix m m ℂ) (hρ_inv : IsUnit ρ.det) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (P : (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) → Prop) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    (∃ F_hom : A ⟶ B, IsXConditional (stateOfDensity (A ⊗ B) ν hν_tr) F_hom ∧
      P F_hom.toLinearMap) ↔
    P (matrixConditionalYLin ν ρ) := by
  intro A B
  have hmarg_inv :
      IsUnit (Matrix.partialTraceRight (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ)).det :=
    hρ_marg ▸ hρ_inv
  obtain ⟨F₀, hF₀_lin, hF₀_uniq⟩ := matrix_conditionalY_unique A B ν hν_tr hmarg_inv
  have hF₀_eq : F₀.toLinearMap = matrixConditionalYLin ν ρ := by rw [hF₀_lin, hρ_marg]
  constructor
  · rintro ⟨F_hom, hcond, hP⟩
    rw [(hF₀_uniq F_hom).mp hcond, hF₀_eq] at hP
    exact hP
  · intro hP
    refine ⟨F₀, (hF₀_uniq F₀).mpr rfl, ?_⟩
    rwa [hF₀_eq]

private lemma exists_conditionalX_prop_iff {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_tr : ν.trace = 1)
    (σ : Matrix n n ℂ) (hσ_inv : IsUnit σ.det) (hσ_marg : Matrix.partialTraceLeft ν = σ)
    (P : (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) → Prop) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    (∃ G_hom : B ⟶ A, IsYConditional (stateOfDensity (A ⊗ B) ν hν_tr) G_hom ∧
      P G_hom.toLinearMap) ↔
    P (matrixConditionalXLin ν σ) := by
  intro A B
  have hmarg_inv :
      IsUnit (Matrix.partialTraceLeft (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ)).det :=
    hσ_marg ▸ hσ_inv
  obtain ⟨G₀, hG₀_lin, hG₀_uniq⟩ := matrix_conditionalX_unique A B ν hν_tr hmarg_inv
  have hG₀_eq : G₀.toLinearMap = matrixConditionalXLin ν σ := by rw [hG₀_lin, hσ_marg]
  constructor
  · rintro ⟨G_hom, hcond, hP⟩
    rw [(hG₀_uniq G_hom).mp hcond, hG₀_eq] at hP
    exact hP
  · intro hP
    refine ⟨G₀, (hG₀_uniq G₀).mpr rfl, ?_⟩
    rwa [hG₀_eq]

/-- Every invertible positive semidefinite matrix is positive definite, connecting Corollary 4.5's
invertible-marginal hypothesis to Lemma 5.1 and Theorem 5.3. -/
theorem posDef_of_posSemidef_of_isUnit_det {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) (hdet : IsUnit M.det) :
    M.PosDef := by
  have hM_herm : M.IsHermitian := hM.isHermitian
  rw [hM_herm.posDef_iff_eigenvalues_pos]
  intro i
  refine lt_of_le_of_ne (hM.eigenvalues_nonneg i) fun hzero => ?_
  have hspec := congrArg Matrix.det hM_herm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal] at hspec
  have hprod : (∏ j : m, (RCLike.ofReal (K := ℂ) ∘ hM_herm.eigenvalues) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Function.comp_apply, ← hzero, RCLike.ofReal_zero])
  rw [hprod, mul_zero, zero_mul] at hspec
  exact hdet.ne_zero hspec

/-- If $\nu \ge 0$ and $\rho = \mathrm{Tr}_{\mathcal{B}}(\nu)$ is invertible, then $\rho > 0$
(Corollary 4.5 to Lemma 5.1). -/
theorem posDef_partialTraceRight_of_isUnit_det {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.PosSemidef)
    (hdet : IsUnit (Matrix.partialTraceRight ν).det) :
    (Matrix.partialTraceRight ν).PosDef :=
  posDef_of_posSemidef_of_isUnit_det hν.partialTraceRight hdet

/-- If $\nu \ge 0$ and $\sigma = \mathrm{Tr}_{\mathcal{A}}(\nu)$ is invertible, then $\sigma > 0$
(Corollary 4.5 to Lemma 5.1). -/
theorem posDef_partialTraceLeft_of_isUnit_det {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.PosSemidef)
    (hdet : IsUnit (Matrix.partialTraceLeft ν).det) :
    (Matrix.partialTraceLeft ν).PosDef :=
  posDef_of_posSemidef_of_isUnit_det hν.partialTraceLeft hdet

/-- **Lemma 5.1 (left conditional $F$)** (`lem:necessaryconditional`): for a bipartite Hermitian
state $\nu$ ($\mathrm{Tr}(\nu) = 1$) with positive-definite reduced density
$\rho = \mathrm{Tr}_{\mathcal{B}}(\nu)$, the following are equivalent for
$F = \mathrm{matrixConditionalYLin}\ \nu\ \rho$:
1. There exists a $*$-preserving conditional morphism $F : \mathcal{B} \to \mathcal{A}$
   (i.e. $F_{\mathrm{hom}} : A \to B$ in `MatrixAlgOpObj` with `IsXConditional ζ F_hom`),
2. $[\rho, \mathrm{Tr}_{\mathcal{B}}(\nu (\mathds{1}_m \otimes B))] = 0$
   for all $B \in \mathcal{B}$,
3. $[\rho, \mathrm{Tr}_{\mathcal{B}}(\nu (\mathds{1}_m \otimes E_{kl}^{(n)}))] = 0$
   for all matrix units $E_{kl}^{(n)}$,
4. $\mathrm{Ad}_{\rho^{it}}(F(B)) = F(B)$ for all $t \in \mathbb{R}$ and $B \in \mathcal{B}$. -/
theorem lemma5_1_necessaryConditionalY {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (hν_tr : ν.trace = 1) (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef)
    (hρ_marg : Matrix.partialTraceRight ν = ρ) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    let ζ := stateOfDensity (A ⊗ B) ν hν_tr
    let F := matrixConditionalYLin ν ρ
    ((∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ IsStarPreserving F_hom) ↔
      (∀ B_mat : Matrix n n ℂ,
        ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) =
          Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) * ρ)) ∧
    ((∀ B_mat : Matrix n n ℂ,
        ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) =
          Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) * ρ) ↔
      (∀ k l : n,
        ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ Matrix.single k l (1 : ℂ))) =
          Matrix.partialTraceRight
            (ν * ((1 : Matrix m m ℂ) ⊗ₖ Matrix.single k l (1 : ℂ))) * ρ)) ∧
    ((∀ B_mat : Matrix n n ℂ,
        ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) =
          Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) * ρ) ↔
      (∀ (t : ℝ) (B_mat : Matrix n n ℂ),
        Matrix.unitaryChannel (modularUnitary ρ t) (F B_mat) = F B_mat)) := by
  intro A B ζ F
  have hρ : ρ.IsHermitian := hρ_pos.isHermitian
  have hρ_inv : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  have hFB_eq : ∀ B_mat : Matrix n n ℂ,
      F B_mat = Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B_mat)) * ρ⁻¹ := by
    intro B_mat
    change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B_mat) * ν) * ρ⁻¹ = _
    rw [← partialTraceRight_mul_one_kronecker_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [isStarPreserving_iff_isStarPreservingMap]
    exact (exists_conditionalY_prop_iff ν hν_tr ρ hρ_inv hρ_marg Matrix.IsStarPreservingMap).trans
      (matrixConditionalYLin_isStarPreservingMap_iff ν hν ρ hρ hρ_inv)
  · constructor
    · intro hB k l
      exact hB (Matrix.single k l (1 : ℂ))
    · intro hunit B_mat
      have hB_sum : B_mat = ∑ k : n, ∑ l : n, B_mat k l • Matrix.single k l (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single B_mat]
        simp [Matrix.smul_single]
      conv_lhs => rw [hB_sum]
      conv_rhs => rw [hB_sum]
      simp only [kronecker_sum, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.mul_smul,
        ← partialTraceRightLin_apply, map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [partialTraceRightLin_apply, hunit k l]
  · constructor
    · intro hcomm t B_mat
      rw [hFB_eq B_mat]
      exact unitaryChannel_modularUnitary_mul_inv_eq hρ hρ_inv (hcomm B_mat) t
    · intro hmod B_mat
      have hcommF : ρ * F B_mat = F B_mat * ρ :=
        commute_of_modularUnitary_inv hρ_pos (fun t => hmod t B_mat)
      rw [hFB_eq B_mat] at hcommF
      have h2 := congrArg (fun M => M * ρ) hcommF
      rw [Matrix.mul_assoc _ ρ⁻¹ ρ, Matrix.nonsing_inv_mul _ hρ_inv, mul_one,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ_inv, mul_one] at h2
      exact h2

/-- **Lemma 5.1 (right conditional $G$)** (`lem:necessaryconditional`): symmetric equivalence for
$G = \mathrm{matrixConditionalXLin}\ \nu\ \sigma$. -/
theorem lemma5_1_necessaryConditionalX {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (hν_tr : ν.trace = 1) (σ : Matrix n n ℂ) (hσ_pos : σ.PosDef)
    (hσ_marg : Matrix.partialTraceLeft ν = σ) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    let ζ := stateOfDensity (A ⊗ B) ν hν_tr
    let G := matrixConditionalXLin ν σ
    ((∃ G_hom : B ⟶ A, IsYConditional ζ G_hom ∧ IsStarPreserving G_hom) ↔
      (∀ A_mat : Matrix m m ℂ,
        σ * Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) =
          Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) * σ)) ∧
    ((∀ A_mat : Matrix m m ℂ,
        σ * Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) =
          Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) * σ) ↔
      (∀ i j : m,
        σ * Matrix.partialTraceLeft (ν * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ))) =
          Matrix.partialTraceLeft
            (ν * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ))) * σ)) ∧
    ((∀ A_mat : Matrix m m ℂ,
        σ * Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) =
          Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) * σ) ↔
      (∀ (t : ℝ) (A_mat : Matrix m m ℂ),
        Matrix.unitaryChannel (modularUnitary σ t) (G A_mat) = G A_mat)) := by
  intro A B ζ G
  have hσ : σ.IsHermitian := hσ_pos.isHermitian
  have hσ_inv : IsUnit σ.det := hσ_pos.det_pos.ne'.isUnit
  have hGA_eq : ∀ A_mat : Matrix m m ℂ,
      G A_mat = σ⁻¹ * Matrix.partialTraceLeft (ν * (A_mat ⊗ₖ (1 : Matrix n n ℂ))) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [isStarPreserving_iff_isStarPreservingMap]
    exact (exists_conditionalX_prop_iff ν hν_tr σ hσ_inv hσ_marg Matrix.IsStarPreservingMap).trans
      (matrixConditionalXLin_isStarPreservingMap_iff ν hν σ hσ hσ_inv)
  · constructor
    · intro hA i j
      exact hA (Matrix.single i j (1 : ℂ))
    · intro hunit A_mat
      have hA_sum : A_mat = ∑ i : m, ∑ j : m, A_mat i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single A_mat]
        simp [Matrix.smul_single]
      conv_lhs => rw [hA_sum]
      conv_rhs => rw [hA_sum]
      simp only [sum_kronecker, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul,
        ← partialTraceLeftLin_apply, map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [partialTraceLeftLin_apply, hunit i j]
  · constructor
    · intro hcomm t A_mat
      rw [hGA_eq A_mat, inv_mul_eq_mul_inv_of_mul_eq hσ_inv (hcomm A_mat)]
      exact unitaryChannel_modularUnitary_mul_inv_eq hσ hσ_inv (hcomm A_mat) t
    · intro hmod A_mat
      have hcommG : σ * G A_mat = G A_mat * σ :=
        commute_of_modularUnitary_inv hσ_pos (fun t => hmod t A_mat)
      rw [hGA_eq A_mat] at hcommG
      have h2 := congrArg (fun M => σ * M) hcommG
      rw [← Matrix.mul_assoc σ σ⁻¹ _, Matrix.mul_nonsing_inv _ hσ_inv, one_mul,
        ← Matrix.mul_assoc σ _ _, ← Matrix.mul_assoc σ σ⁻¹ _,
        Matrix.mul_nonsing_inv _ hσ_inv, one_mul] at h2
      exact h2

/-! ### Theorem 5.3, Acausal Belief Propagation (Footnote 12), and Corollary 5.13 -/

private lemma cfc_sqrt_inv_commute_and_unitaryChannel {m : Type*} [Fintype m] [DecidableEq m]
    {ρ M : Matrix m m ℂ} (hρ_pos : ρ.PosDef) (hcomm : ρ * M = M * ρ) :
    let R := CFC.sqrt ρ⁻¹
    R * M = M * R ∧
    M * ρ⁻¹ = Matrix.unitaryChannel R M ∧
    ρ⁻¹ * M = Matrix.unitaryChannel R M := by
  intro R
  have hρ_inv_herm : ρ⁻¹.IsHermitian := hρ_pos.inv.isHermitian
  have hρ_inv_nonneg : (0 : Matrix m m ℂ) ≤ ρ⁻¹ :=
    Matrix.nonneg_iff_posSemidef.mpr hρ_pos.inv.posSemidef
  have hcomm_inv : ρ⁻¹ * M = M * ρ⁻¹ :=
    inv_mul_eq_mul_inv_of_mul_eq hρ_pos.det_pos.ne'.isUnit hcomm
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ⁻¹)).1
  have hR_sq : R * R = ρ⁻¹ := CFC.sqrt_mul_sqrt_self ρ⁻¹ hρ_inv_nonneg
  have hR_comm : R * M = M * R := by
    have hR_cfc : R = cfc (fun x : ℝ => (NNReal.sqrt x.toNNReal : ℝ)) ρ⁻¹ := by
      dsimp only [R]; rw [CFC.sqrt_eq_cfc]
      exact cfc_nnreal_eq_real NNReal.sqrt ρ⁻¹
    rw [hR_cfc]
    exact hρ_inv_herm.cfc_mul_eq_mul_cfc hρ_inv_herm hcomm_inv _
  refine ⟨hR_comm, ?_, ?_⟩
  · calc
      M * ρ⁻¹ = M * (R * R) := by rw [← hR_sq]
      _ = (M * R) * R := by rw [Matrix.mul_assoc]
      _ = R * M * Rᴴ := by rw [← hR_comm, hR_herm.eq]
      _ = Matrix.unitaryChannel R M := rfl
  · calc
      ρ⁻¹ * M = R * (R * M) := by rw [← hR_sq, Matrix.mul_assoc]
      _ = R * (M * R) := by rw [hR_comm]
      _ = R * M * Rᴴ := by rw [← Matrix.mul_assoc, hR_herm.eq]
      _ = Matrix.unitaryChannel R M := rfl

/-- Leifer–Spekkens acausal conditional map
$B \mapsto \mathrm{Ad}_{\rho^{-1/2}}\big(\mathrm{Tr}_{\mathcal{B}}(\nu(\mathds{1}_m \otimes
B))\big)$
(Footnote 12, `conditionals_arXiv_v3.tex:1524`). -/
noncomputable def acausalConditionalLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun B :=
    Matrix.unitaryChannel (CFC.sqrt ρ⁻¹)
      (Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)))
  map_add' B₁ B₂ := by
    simp [Matrix.kronecker_add, Matrix.mul_add, Matrix.partialTraceRight_add, map_add]
  map_smul' c B := by
    simp [Matrix.kronecker_smul, Matrix.partialTraceRight_smul, map_smul]

@[simp]
theorem acausalConditionalLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ)
    (B : Matrix n n ℂ) :
    acausalConditionalLin ν ρ B =
      Matrix.unitaryChannel (CFC.sqrt ρ⁻¹)
        (Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B))) :=
  rfl

/-- Leifer–Spekkens acausal belief propagation map
$A \mapsto \mathrm{Tr}_{\mathcal{A}}\big(\nu(\mathrm{Ad}_{\rho^{-1/2}}(A) \otimes
\mathds{1}_n)\big)$
(Footnote 12, `conditionals_arXiv_v3.tex:1524`). -/
noncomputable def acausalBeliefPropLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A :=
    Matrix.partialTraceLeft
      (ν * (Matrix.unitaryChannel (CFC.sqrt ρ⁻¹) A ⊗ₖ (1 : Matrix n n ℂ)))
  map_add' A₁ A₂ := by
    simp [map_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.partialTraceLeft_add]
  map_smul' c A := by
    simp [map_smul, Matrix.smul_kronecker, Matrix.partialTraceLeft_smul]

@[simp]
theorem acausalBeliefPropLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ)
    (A : Matrix m m ℂ) :
    acausalBeliefPropLin ν ρ A =
      Matrix.partialTraceLeft
        (ν * (Matrix.unitaryChannel (CFC.sqrt ρ⁻¹) A ⊗ₖ (1 : Matrix n n ℂ))) :=
  rfl

/-- The Hilbert–Schmidt dual of `acausalConditionalLin ν ρ` is `acausalBeliefPropLin ν ρ`
(Footnote 12, `conditionals_arXiv_v3.tex:1524`). -/
theorem adjointMap_acausalConditionalLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ) :
    Matrix.adjointMap (acausalConditionalLin ν ρ) = acausalBeliefPropLin ν ρ := by
  refine (adjointMap_unique (acausalConditionalLin ν ρ) (acausalBeliefPropLin ν ρ)
    fun A B => ?_).symm
  let R := CFC.sqrt ρ⁻¹
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ⁻¹)).1
  have hkron_comm :
      ((1 : Matrix m m ℂ) ⊗ₖ B) * (Matrix.unitaryChannel R A ⊗ₖ (1 : Matrix n n ℂ)) =
      (Matrix.unitaryChannel R A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]
  calc
    (acausalBeliefPropLin ν ρ A * B).trace =
        (ν * (Matrix.unitaryChannel R A ⊗ₖ (1 : Matrix n n ℂ)) *
          ((1 : Matrix m m ℂ) ⊗ₖ B)).trace :=
      trace_partialTraceLeft_mul _ B
    _ = (ν * (((1 : Matrix m m ℂ) ⊗ₖ B) *
          (Matrix.unitaryChannel R A ⊗ₖ (1 : Matrix n n ℂ)))).trace := by
      rw [Matrix.mul_assoc, hkron_comm]
    _ = (Matrix.unitaryChannel R A *
          Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B))).trace := by
      rw [← Matrix.mul_assoc, ← trace_partialTraceRight_mul, Matrix.trace_mul_comm]
    _ = (A * (R * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) * Rᴴ)).trace := by
      change ((R * A * Rᴴ) * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B))).trace = _
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm R, hR_herm.eq]
      simp only [Matrix.mul_assoc]
    _ = (A * acausalConditionalLin ν ρ B).trace := rfl

/-- On the conditional domain $\mathcal{B}_\nu$, the quantum conditional $F$ agrees with
`acausalConditionalLin ν ρ` (Footnote 12, `conditionals_arXiv_v3.tex:1524`). -/
theorem matrixConditionalYLin_eq_acausalConditionalLin_of_mem_domain {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ν : Matrix (m × n) (m × n) ℂ) (hν : ν.IsHermitian)
    (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (B : Matrix n n ℂ) (hB : B ∈ conditionalDomainRight ν hν ρ hρ_pos.isHermitian hρ_marg) :
    matrixConditionalYLin ν ρ B = acausalConditionalLin ν ρ B := by
  have hcomm := mem_conditionalDomainRight.mp hB
  obtain ⟨_, hunit, _⟩ := cfc_sqrt_inv_commute_and_unitaryChannel hρ_pos hcomm
  change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹ = _
  rw [← partialTraceRight_mul_one_kronecker_eq, hunit, acausalConditionalLin_apply]

/-- On the commutant $\mathcal{A}_{\rho^c}$, the dual conditional $F^*$ agrees with
`acausalBeliefPropLin ν ρ` (Footnote 12, `conditionals_arXiv_v3.tex:1524`). -/
theorem adjointMap_matrixConditionalYLin_eq_acausalBeliefPropLin_of_mem_commutant {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef)
    (A : Matrix m m ℂ) (hA : A ∈ commutantSubalgebra ρ hρ_pos.isHermitian) :
    Matrix.adjointMap (matrixConditionalYLin ν ρ) A = acausalBeliefPropLin ν ρ A := by
  obtain ⟨_, _, hunit⟩ :=
    cfc_sqrt_inv_commute_and_unitaryChannel hρ_pos (mem_commutantSubalgebra.mp hA)
  rw [adjointMap_matrixConditionalYLin, hunit, acausalBeliefPropLin_apply]

private theorem partialTraceRight_one_kronecker_conjTranspose_mul_self_posSemidef
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (S : Matrix (m × n) (m × n) ℂ) (C : Matrix n n ℂ) :
    (Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ (Cᴴ * C)) * (Sᴴ * S))).PosSemidef := by
  let K : Matrix ((m × n) × n) m ℂ :=
    Matrix.of fun ⟨⟨p, q⟩, c⟩ i => ∑ j : n, star (C c j) * S (p, q) (i, j)
  have hrewrite : Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ (Cᴴ * C)) * (Sᴴ * S)) =
      Kᴴ * K := by
    ext i₁ i₂
    simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply, star_sum, star_mul',
      star_star, Fintype.sum_prod_type, ite_mul, zero_mul, one_mul]
    conv_lhs =>
      arg 2; ext j; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => arg 2; ext p; arg 2; ext q; arg 2; ext c; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext y'; arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext y'; arg 2; ext p; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext y'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hrewrite]
  exact Matrix.posSemidef_conjTranspose_mul_self K

private theorem partialTraceLeft_conjTranspose_mul_self_kronecker_one_posSemidef
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix (m × n) (m × n) ℂ) (C : Matrix m m ℂ) :
    (Matrix.partialTraceLeft ((Sᴴ * S) * ((Cᴴ * C) ⊗ₖ (1 : Matrix n n ℂ)))).PosSemidef := by
  let L : Matrix ((m × n) × m) n ℂ :=
    Matrix.of fun ⟨⟨p, q⟩, c⟩ j => ∑ i : m, star (C c i) * S (p, q) (i, j)
  have hrewrite : Matrix.partialTraceLeft ((Sᴴ * S) * ((Cᴴ * C) ⊗ₖ (1 : Matrix n n ℂ))) =
      Lᴴ * L := by
    ext j₁ j₂
    simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply, star_sum, star_mul',
      star_star, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext i'; arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext i'; arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => arg 2; ext i'; arg 2; ext p; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext i'; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hrewrite]
  exact Matrix.posSemidef_conjTranspose_mul_self L

private lemma acausalConditionalLin_isPositiveMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {ν : Matrix (m × n) (m × n) ℂ} (hν_pos : ν.PosSemidef) (ρ : Matrix m m ℂ) :
    Matrix.IsPositiveMap (acausalConditionalLin ν ρ) := by
  classical
  intro B hB_pos
  obtain ⟨C, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self B).mp hB_pos
  obtain ⟨S, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self ν).mp hν_pos
  change (Matrix.unitaryChannel (CFC.sqrt ρ⁻¹)
    (Matrix.partialTraceRight ((Sᴴ * S) * ((1 : Matrix m m ℂ) ⊗ₖ (Cᴴ * C))))).PosSemidef
  rw [partialTraceRight_mul_one_kronecker_eq]
  have hpsd := partialTraceRight_one_kronecker_conjTranspose_mul_self_posSemidef S C
  exact hpsd.mul_mul_conjTranspose_same (CFC.sqrt ρ⁻¹)

private lemma acausalBeliefPropLin_isPositiveMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν_pos : ν.PosSemidef)
    (ρ : Matrix m m ℂ) :
    Matrix.IsPositiveMap (acausalBeliefPropLin ν ρ) := by
  rw [← adjointMap_acausalConditionalLin]
  exact (acausalConditionalLin_isPositiveMap hν_pos ρ).adjointMap

/-- Key positivity identity (Eq. 5.4): whenever $B \in \mathcal{B}_\nu$ is positive semidefinite
and $\nu$ is positive semidefinite with positive-definite $\rho$, $F(B)$ is positive
semidefinite. -/
theorem matrixConditionalYLin_posSemidef_of_mem_domain {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν_pos : ν.PosSemidef)
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef)
    {B : Matrix n n ℂ} (hB_pos : B.PosSemidef)
    (hB_dom : ρ * Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) =
      Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B)) * ρ) :
    (matrixConditionalYLin ν ρ B).PosSemidef := by
  obtain ⟨_, hunit, _⟩ := cfc_sqrt_inv_commute_and_unitaryChannel hρ_pos hB_dom
  have hF_eq : matrixConditionalYLin ν ρ B = acausalConditionalLin ν ρ B := by
    change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹ = _
    rw [← partialTraceRight_mul_one_kronecker_eq, hunit, acausalConditionalLin_apply]
  rw [hF_eq]
  exact acausalConditionalLin_isPositiveMap hν_pos ρ hB_pos

/-- **Theorem 5.3 (left conditional $F$, linear-map form)**
(`thm:preservingimpliespositiveconditionals`): $F$ is a positive linear map if and only if
$F$ is $*$-preserving. -/
theorem thm5_3_starPreserving_iff_positiveY {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef) :
    let F := matrixConditionalYLin ν ρ
    Matrix.IsPositiveMap F ↔ Matrix.IsStarPreservingMap F := by
  intro F
  refine ⟨fun hpos => hpos.isStarPreservingMap, fun hstar B hB_pos => ?_⟩
  have hcomm := (matrixConditionalYLin_isStarPreservingMap_iff ν hν_pos.isHermitian
    ρ hρ_pos.isHermitian hρ_pos.det_pos.ne'.isUnit).mp hstar B
  exact matrixConditionalYLin_posSemidef_of_mem_domain hν_pos hρ_pos hB_pos hcomm

/-- **Theorem 5.3 (left conditional $F$, categorical form)**
(`thm:preservingimpliespositiveconditionals`): a positive conditional $F : \mathcal{B} \to
\mathcal{A}$ exists if and only if a $*$-preserving conditional exists (and hence iff any of the
four equivalent conditions in Lemma 5.1 holds). -/
theorem thm5_3_exists_positiveConditionalY_iff {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (hν_tr : ν.trace = 1) (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef)
    (hρ_marg : Matrix.partialTraceRight ν = ρ) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    let ζ := stateOfDensity (A ⊗ B) ν hν_tr
    (∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ Matrix.IsPositiveMap F_hom.toLinearMap) ↔
      (∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ IsStarPreserving F_hom) := by
  intro A B ζ
  have hρ_inv : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  have h1 := exists_conditionalY_prop_iff ν hν_tr ρ hρ_inv hρ_marg Matrix.IsPositiveMap
  have h2 := exists_conditionalY_prop_iff ν hν_tr ρ hρ_inv hρ_marg Matrix.IsStarPreservingMap
  simp_rw [isStarPreserving_iff_isStarPreservingMap]
  exact h1.trans ((thm5_3_starPreserving_iff_positiveY ν hν_pos ρ hρ_pos).trans h2.symm)

/-- Key positivity identity for $G$ whenever $A \in \mathcal{A}_\nu$ is positive semidefinite. -/
theorem matrixConditionalXLin_posSemidef_of_mem_domain {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν_pos : ν.PosSemidef)
    {σ : Matrix n n ℂ} (hσ_pos : σ.PosDef)
    {A : Matrix m m ℂ} (hA_pos : A.PosSemidef)
    (hA_dom : σ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) =
      Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) * σ) :
    (matrixConditionalXLin ν σ A).PosSemidef := by
  let M := Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ)))
  obtain ⟨_, _, hunit⟩ := cfc_sqrt_inv_commute_and_unitaryChannel hσ_pos hA_dom
  obtain ⟨C, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self A).mp hA_pos
  obtain ⟨S, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self ν).mp hν_pos
  have hM_psd : M.PosSemidef :=
    partialTraceLeft_conjTranspose_mul_self_kronecker_one_posSemidef S C
  have hG_eq : matrixConditionalXLin (Sᴴ * S) σ (Cᴴ * C) =
      CFC.sqrt σ⁻¹ * M * (CFC.sqrt σ⁻¹)ᴴ := by
    change σ⁻¹ * M = Matrix.unitaryChannel (CFC.sqrt σ⁻¹) M
    exact hunit
  rw [hG_eq]
  exact hM_psd.mul_mul_conjTranspose_same (CFC.sqrt σ⁻¹)

/-- **Theorem 5.3 (right conditional $G$, linear-map form)**
(`thm:preservingimpliespositiveconditionals`): $G$ is a positive linear map if and only if
$G$ is $*$-preserving. -/
theorem thm5_3_starPreserving_iff_positiveX {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (σ : Matrix n n ℂ) (hσ_pos : σ.PosDef) :
    let G := matrixConditionalXLin ν σ
    Matrix.IsPositiveMap G ↔ Matrix.IsStarPreservingMap G := by
  intro G
  refine ⟨fun hpos => hpos.isStarPreservingMap, fun hstar A hA_pos => ?_⟩
  have hcomm := (matrixConditionalXLin_isStarPreservingMap_iff ν hν_pos.isHermitian
    σ hσ_pos.isHermitian hσ_pos.det_pos.ne'.isUnit).mp hstar A
  exact matrixConditionalXLin_posSemidef_of_mem_domain hν_pos hσ_pos hA_pos hcomm

/-- **Theorem 5.3 (right conditional $G$, categorical form)**
(`thm:preservingimpliespositiveconditionals`): a positive conditional $G : \mathcal{A} \to
\mathcal{B}$ exists if and only if a $*$-preserving conditional exists (and hence iff any of the
four equivalent conditions in Lemma 5.1 holds). -/
theorem thm5_3_exists_positiveConditionalX_iff {m n : Type u} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (hν_tr : ν.trace = 1) (σ : Matrix n n ℂ) (hσ_pos : σ.PosDef)
    (hσ_marg : Matrix.partialTraceLeft ν = σ) :
    let A : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk m
    let B : MatrixAlgOpObj.{u} := MatrixAlgOpObj.mk n
    let ζ := stateOfDensity (A ⊗ B) ν hν_tr
    (∃ G_hom : B ⟶ A, IsYConditional ζ G_hom ∧ Matrix.IsPositiveMap G_hom.toLinearMap) ↔
      (∃ G_hom : B ⟶ A, IsYConditional ζ G_hom ∧ IsStarPreserving G_hom) := by
  intro A B ζ
  have hσ_inv : IsUnit σ.det := hσ_pos.det_pos.ne'.isUnit
  have h1 := exists_conditionalX_prop_iff ν hν_tr σ hσ_inv hσ_marg Matrix.IsPositiveMap
  have h2 := exists_conditionalX_prop_iff ν hν_tr σ hσ_inv hσ_marg Matrix.IsStarPreservingMap
  simp_rw [isStarPreserving_iff_isStarPreservingMap]
  exact h1.trans ((thm5_3_starPreserving_iff_positiveX ν hν_pos σ hσ_pos).trans h2.symm)

/-- **Corollary 5.13 (Heisenberg picture)** (`cor:restrictionpositiveunital`): the restrictions
$\mathcal{B}_\nu \hookrightarrow \mathcal{B} \xrightarrow{F} \mathcal{A}$ and
$\mathcal{A}_\nu \hookrightarrow \mathcal{A} \xrightarrow{G} \mathcal{B}$ are positive unital
maps from operator systems to $C^*$-algebras. -/
theorem cor5_13_restriction_positive_unital {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (σ : Matrix n n ℂ) (hσ_pos : σ.PosDef) (hσ_marg : Matrix.partialTraceLeft ν = σ) :
    let domB := conditionalDomainRight ν hν_pos.isHermitian ρ hρ_pos.isHermitian hρ_marg
    let domA := conditionalDomainLeft ν hν_pos.isHermitian σ hσ_pos.isHermitian hσ_marg
    let resF : domB →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix m m ℂ)) :=
      (OperatorSubsystem.topEquiv _).toLinearMap.comp
        ((matrixConditionalYLin ν ρ).comp domB.subtype)
    let resG : domA →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix n n ℂ)) :=
      (OperatorSubsystem.topEquiv _).toLinearMap.comp
        ((matrixConditionalXLin ν σ).comp domA.subtype)
    OperatorSubsystem.IsPositive resF ∧ OperatorSubsystem.IsUnital resF ∧
    OperatorSubsystem.IsPositive resG ∧ OperatorSubsystem.IsUnital resG := by
  intro domB domA resF resG
  have hρ_det_unit : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  have hσ_det_unit : IsUnit σ.det := hσ_pos.det_pos.ne'.isUnit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [Matrix.nonneg_iff_posSemidef] at hB ⊢
    exact matrixConditionalYLin_posSemidef_of_mem_domain hν_pos hρ_pos hB
      (mem_conditionalDomainRight.mp B.property)
  · apply Subtype.ext
    change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * ν) * ρ⁻¹ = 1
    rw [Matrix.one_kronecker_one, one_mul, hρ_marg, Matrix.mul_nonsing_inv _ hρ_det_unit]
  · intro A hA
    rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
    have hA_prop := mem_conditionalDomainLeft.mp A.property
    rw [← partialTraceLeft_mul_kronecker_one_eq] at hA_prop
    exact matrixConditionalXLin_posSemidef_of_mem_domain hν_pos hσ_pos hA hA_prop
  · apply Subtype.ext
    change σ⁻¹ * Matrix.partialTraceLeft (ν * ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))) = 1
    rw [Matrix.one_kronecker_one, mul_one, hσ_marg, Matrix.nonsing_inv_mul _ hσ_det_unit]

/-- **Corollary 5.13 (Schrödinger picture)** (`cor:restrictionpositiveunital`): the restrictions
$\mathcal{A}_{\rho^c} \hookrightarrow \mathcal{A} \xrightarrow{F^*} \mathcal{B}$ and
$\mathcal{B}_{\sigma^c} \hookrightarrow \mathcal{B} \xrightarrow{G^*} \mathcal{A}$ are
positive trace-preserving maps between $C^*$-algebras. -/
theorem cor5_13_hsAdjoint_positive_tracePreserving {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (hν_pos : ν.PosSemidef)
    (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (σ : Matrix n n ℂ) (hσ_pos : σ.PosDef) (hσ_marg : Matrix.partialTraceLeft ν = σ) :
    let commA := OperatorSubsystem.ofStarSubalgebra (commutantSubalgebra ρ hρ_pos.isHermitian)
    let commB := OperatorSubsystem.ofStarSubalgebra (commutantSubalgebra σ hσ_pos.isHermitian)
    let Fstar := Matrix.adjointMap (matrixConditionalYLin ν ρ)
    let Gstar := Matrix.adjointMap (matrixConditionalXLin ν σ)
    let resFstar : commA →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix n n ℂ)) :=
      (OperatorSubsystem.topEquiv _).toLinearMap.comp (Fstar.comp commA.subtype)
    let resGstar : commB →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix m m ℂ)) :=
      (OperatorSubsystem.topEquiv _).toLinearMap.comp (Gstar.comp commB.subtype)
    OperatorSubsystem.IsPositive resFstar ∧
    Matrix.IsTracePreservingMap Fstar ∧
    (∀ A ∈ commutantSubalgebra ρ hρ_pos.isHermitian, (Fstar A).trace = A.trace) ∧
    OperatorSubsystem.IsPositive resGstar ∧
    Matrix.IsTracePreservingMap Gstar ∧
    (∀ B ∈ commutantSubalgebra σ hσ_pos.isHermitian, (Gstar B).trace = B.trace) := by
  intro commA commB Fstar Gstar resFstar resGstar
  have hρ_det_unit : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  have hσ_det_unit : IsUnit σ.det := hσ_pos.det_pos.ne'.isUnit
  have hF_tp : Matrix.IsTracePreservingMap Fstar := by
    intro A
    have h1 : (Fstar A * 1).trace = (A * matrixConditionalYLin ν ρ 1).trace :=
      Matrix.trace_mul_adjointMap_eq _ A 1
    have hF1 : matrixConditionalYLin ν ρ 1 = 1 := by
      change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * ν) * ρ⁻¹ = 1
      rw [Matrix.one_kronecker_one, one_mul, hρ_marg, Matrix.mul_nonsing_inv _ hρ_det_unit]
    simpa [hF1] using h1
  have hG_tp : Matrix.IsTracePreservingMap Gstar := by
    intro B
    have h1 : (Gstar B * 1).trace = (B * matrixConditionalXLin ν σ 1).trace :=
      Matrix.trace_mul_adjointMap_eq _ B 1
    have hG1 : matrixConditionalXLin ν σ 1 = 1 := by
      change σ⁻¹ * Matrix.partialTraceLeft (ν * ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))) = 1
      rw [Matrix.one_kronecker_one, mul_one, hσ_marg, Matrix.nonsing_inv_mul _ hσ_det_unit]
    simpa [hG1] using h1
  refine ⟨?_, hF_tp, fun A _ => hF_tp A, ?_, hG_tp, fun B _ => hG_tp B⟩
  · intro A hA
    rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
    have hA_mem : (A : Matrix m m ℂ) ∈ commutantSubalgebra ρ hρ_pos.isHermitian :=
      (OperatorSubsystem.mem_ofStarSubalgebra _ _).mp A.property
    change (Fstar (A : Matrix m m ℂ)).PosSemidef
    rw [adjointMap_matrixConditionalYLin_eq_acausalBeliefPropLin_of_mem_commutant
      ν ρ hρ_pos (A : Matrix m m ℂ) hA_mem]
    exact acausalBeliefPropLin_isPositiveMap hν_pos ρ hA
  · intro B hB
    rw [Matrix.nonneg_iff_posSemidef] at hB ⊢
    have hB_mem : (B : Matrix n n ℂ) ∈ commutantSubalgebra σ hσ_pos.isHermitian :=
      (OperatorSubsystem.mem_ofStarSubalgebra _ _).mp B.property
    obtain ⟨_, hunit, _⟩ :=
      cfc_sqrt_inv_commute_and_unitaryChannel hσ_pos (mem_commutantSubalgebra.mp hB_mem)
    have hRBR_psd : ((B : Matrix n n ℂ) * σ⁻¹).PosSemidef := by
      rw [hunit]; exact hB.mul_mul_conjTranspose_same (CFC.sqrt σ⁻¹)
    obtain ⟨C, hC⟩ :=
      (posSemidef_iff_exists_conjTranspose_mul_self ((B : Matrix n n ℂ) * σ⁻¹)).mp hRBR_psd
    obtain ⟨S, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self ν).mp hν_pos
    change (Gstar (B : Matrix n n ℂ)).PosSemidef
    rw [adjointMap_matrixConditionalXLin (Sᴴ * S) σ (B : Matrix n n ℂ), ← hC]
    exact partialTraceRight_one_kronecker_conjTranspose_mul_self_posSemidef S C

/-- Pointwise characterization of the right conditional domain $\mathcal{B}_\nu$:
$B \in \mathcal{B}_\nu$ if and only if $F(B^\dagger) = F(B)^\dagger$
(Definition 5.5, Eq. 5.7). -/
theorem mem_conditionalDomainRight_iff_starPreserving {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.IsHermitian)
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (B : Matrix n n ℂ) :
    B ∈ conditionalDomainRight ν hν ρ hρ_pos.isHermitian hρ_marg ↔
      matrixConditionalYLin ν ρ Bᴴ = (matrixConditionalYLin ν ρ B)ᴴ := by
  have hρ_inv : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  let F := matrixConditionalYLin ν ρ
  let M := Matrix.partialTraceRight (ν * ((1 : Matrix m m ℂ) ⊗ₖ B))
  have hFB : F B = M * ρ⁻¹ := by
    change Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹ = _
    rw [← partialTraceRight_mul_one_kronecker_eq]
  have hFBdag : (F Bᴴ)ᴴ = ρ⁻¹ * M := by
    change (Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ Bᴴ) * ν) * ρ⁻¹)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hρ_pos.isHermitian.eq,
      ← Matrix.partialTraceRight_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, hν.eq]
  rw [mem_conditionalDomainRight]
  change ρ * M = M * ρ ↔ F Bᴴ = (F B)ᴴ
  conv_rhs => rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_conjTranspose, hFB, hFBdag]
  exact ⟨inv_mul_eq_mul_inv_of_mul_eq hρ_inv, mul_eq_of_inv_mul_eq_mul_inv hρ_inv⟩

/-- Pointwise characterization of the left conditional domain $\mathcal{A}_\nu$:
$A \in \mathcal{A}_\nu$ if and only if $G(A^\dagger) = G(A)^\dagger$
(Definition 5.5, Eq. 5.7). -/
theorem mem_conditionalDomainLeft_iff_starPreserving {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.IsHermitian)
    {σ : Matrix n n ℂ} (hσ_pos : σ.PosDef) (hσ_marg : Matrix.partialTraceLeft ν = σ)
    (A : Matrix m m ℂ) :
    A ∈ conditionalDomainLeft ν hν σ hσ_pos.isHermitian hσ_marg ↔
      matrixConditionalXLin ν σ Aᴴ = (matrixConditionalXLin ν σ A)ᴴ := by
  have hσ_inv : IsUnit σ.det := hσ_pos.det_pos.ne'.isUnit
  let G := matrixConditionalXLin ν σ
  let M := Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * ν)
  have hGA : G A = σ⁻¹ * M := by
    change σ⁻¹ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) = _
    rw [partialTraceLeft_mul_kronecker_one_eq]
  have hGAdag : (G Aᴴ)ᴴ = M * σ⁻¹ := by
    change (σ⁻¹ * Matrix.partialTraceLeft (ν * (Aᴴ ⊗ₖ (1 : Matrix n n ℂ))))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hσ_pos.isHermitian.eq,
      ← Matrix.partialTraceLeft_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, hν.eq]
  rw [mem_conditionalDomainLeft]
  change σ * M = M * σ ↔ G Aᴴ = (G A)ᴴ
  conv_rhs =>
    rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_conjTranspose, hGAdag, hGA, eq_comm]
  exact ⟨inv_mul_eq_mul_inv_of_mul_eq hσ_inv, mul_eq_of_inv_mul_eq_mul_inv hσ_inv⟩

/-- Maximality of the right conditional domain $\mathcal{B}_\nu$: if $E \subseteq \mathcal{B}$
is any operator subsystem on which $F = \mathrm{matrixConditionalYLin}\ \nu\ \rho$ is positive,
then $E \subseteq \mathcal{B}_\nu$ (Section 5). -/
theorem conditionalDomainRight_maximal_of_isPositive {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.IsHermitian)
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) (hρ_marg : Matrix.partialTraceRight ν = ρ)
    (E : OperatorSubsystem (Matrix n n ℂ))
    (hpos : OperatorSubsystem.IsPositive
      ((OperatorSubsystem.topEquiv _).toLinearMap.comp
        ((matrixConditionalYLin ν ρ).comp E.subtype))) :
    (E : Set (Matrix n n ℂ)) ⊆ conditionalDomainRight ν hν ρ hρ_pos.isHermitian hρ_marg := by
  intro B hB
  rw [SetLike.mem_coe, mem_conditionalDomainRight_iff_starPreserving hν hρ_pos hρ_marg]
  exact congrArg Subtype.val (OperatorSubsystem.IsPositive.map_star hpos ⟨B, hB⟩)

/-- Maximality of the left conditional domain $\mathcal{A}_\nu$: if $E \subseteq \mathcal{A}$
is any operator subsystem on which $G = \mathrm{matrixConditionalXLin}\ \nu\ \sigma$ is positive,
then $E \subseteq \mathcal{A}_\nu$ (Section 5). -/
theorem conditionalDomainLeft_maximal_of_isPositive {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ν : Matrix (m × n) (m × n) ℂ} (hν : ν.IsHermitian)
    {σ : Matrix n n ℂ} (hσ_pos : σ.PosDef) (hσ_marg : Matrix.partialTraceLeft ν = σ)
    (E : OperatorSubsystem (Matrix m m ℂ))
    (hpos : OperatorSubsystem.IsPositive
      ((OperatorSubsystem.topEquiv _).toLinearMap.comp
        ((matrixConditionalXLin ν σ).comp E.subtype))) :
    (E : Set (Matrix m m ℂ)) ⊆ conditionalDomainLeft ν hν σ hσ_pos.isHermitian hσ_marg := by
  intro A hA
  rw [SetLike.mem_coe, mem_conditionalDomainLeft_iff_starPreserving hν hσ_pos hσ_marg]
  exact congrArg Subtype.val (OperatorSubsystem.IsPositive.map_star hpos ⟨A, hA⟩)

/-! ### Joint Non-Vacuity Witness (Lemma 5.1, Theorem 5.3, Footnote 12, Corollary 5.13) -/

/-- Concrete non-degenerate `Fin 2 × Fin 2` bipartite state $\nu = v_1 v_1^{\dagger} +
v_2 v_2^{\dagger}$ with $v_1 = (\frac{1}{5}, \frac{2}{5}, 0, 0)^T$ and
$v_2 = (0, 0, \frac{4}{5}, \frac{2}{5})^T$. Both marginals
$\rho = \mathrm{diag}(\frac{1}{5}, \frac{4}{5})$ and
$\sigma = \frac{1}{25}\begin{bmatrix}17 & 10 \\ 10 & 8\end{bmatrix}$ are positive definite and
non-scalar, the modular group $\rho^{it}$ is non-trivial, $F$ satisfies Lemma 5.1 and Theorem 5.3
while agreeing with `acausalConditionalLin`, and Corollary 5.13 applies non-vacuously with
strictly proper left conditional domain $\mathcal{A}_\nu \subsetneq \mathcal{M}_2(\mathbb{C})$.
-/
theorem sec5_positiveConditionals_witness :
    let v₁ : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 0) then 1 / 5 else if p = (0, 1) then 2 / 5 else 0
    let v₂ : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (1, 0) then 4 / 5 else if p = (1, 1) then 2 / 5 else 0
    let ν : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.vecMulVec v₁ (star v₁) + Matrix.vecMulVec v₂ (star v₂)
    let ρ := Matrix.partialTraceRight ν
    let σ := Matrix.partialTraceLeft ν
    ∃ (hν_pos : ν.PosSemidef) (hν_tr : ν.trace = 1)
      (hρ_pos : ρ.PosDef) (hσ_pos : σ.PosDef),
      (∀ c : ℂ, ρ ≠ c • 1) ∧
      (∀ c : ℂ, σ ≠ c • 1) ∧
      (∃ t : ℝ, modularUnitary ρ t ≠ 1) ∧
      (let A : MatrixAlgOpObj.{0} := MatrixAlgOpObj.mk (Fin 2)
       let B : MatrixAlgOpObj.{0} := MatrixAlgOpObj.mk (Fin 2)
       let ζ := stateOfDensity (A ⊗ B) ν hν_tr
       (∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ Matrix.IsPositiveMap F_hom.toLinearMap) ∧
       (∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ IsStarPreserving F_hom)) ∧
      (∀ B_mat : Matrix (Fin 2) (Fin 2) ℂ,
        matrixConditionalYLin ν ρ B_mat = acausalConditionalLin ν ρ B_mat) ∧
      (∃ A_mat : Matrix (Fin 2) (Fin 2) ℂ,
        A_mat ∉ conditionalDomainLeft ν hν_pos.isHermitian σ hσ_pos.isHermitian rfl) ∧
      (let domB := conditionalDomainRight ν hν_pos.isHermitian ρ hρ_pos.isHermitian rfl
       let domA := conditionalDomainLeft ν hν_pos.isHermitian σ hσ_pos.isHermitian rfl
       let resF : domB →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix (Fin 2) (Fin 2) ℂ)) :=
         (OperatorSubsystem.topEquiv _).toLinearMap.comp
           ((matrixConditionalYLin ν ρ).comp domB.subtype)
       let resG : domA →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix (Fin 2) (Fin 2) ℂ)) :=
         (OperatorSubsystem.topEquiv _).toLinearMap.comp
           ((matrixConditionalXLin ν σ).comp domA.subtype)
       OperatorSubsystem.IsPositive resF ∧ OperatorSubsystem.IsUnital resF ∧
       OperatorSubsystem.IsPositive resG ∧ OperatorSubsystem.IsUnital resG) ∧
      (let commA := OperatorSubsystem.ofStarSubalgebra (commutantSubalgebra ρ hρ_pos.isHermitian)
       let commB := OperatorSubsystem.ofStarSubalgebra (commutantSubalgebra σ hσ_pos.isHermitian)
       let Fstar := Matrix.adjointMap (matrixConditionalYLin ν ρ)
       let Gstar := Matrix.adjointMap (matrixConditionalXLin ν σ)
       let resFstar : commA →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix (Fin 2) (Fin 2) ℂ)) :=
         (OperatorSubsystem.topEquiv _).toLinearMap.comp (Fstar.comp commA.subtype)
       let resGstar : commB →ₗ[ℂ] (⊤ : OperatorSubsystem (Matrix (Fin 2) (Fin 2) ℂ)) :=
         (OperatorSubsystem.topEquiv _).toLinearMap.comp (Gstar.comp commB.subtype)
       OperatorSubsystem.IsPositive resFstar ∧ Matrix.IsTracePreservingMap Fstar ∧
       OperatorSubsystem.IsPositive resGstar ∧ Matrix.IsTracePreservingMap Gstar) := by
  intro v₁ v₂ ν ρ σ
  have hν_pos : ν.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v₁).add (Matrix.posSemidef_vecMulVec_self_star v₂)
  have hν_tr : ν.trace = 1 := by
    simp only [ν, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, v₁, v₂]
    norm_num
  have hρ_eq :
      ρ = Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 / 5 : ℂ) else (4 / 5 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ν, Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, map_div₀, map_ofNat, v₁, v₂] <;>
      norm_num
  have hρ_pos : ρ.PosDef := by
    rw [hρ_eq]; exact Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hσ_herm : σ.IsHermitian := hν_pos.partialTraceLeft.isHermitian
  have hσ_eq :
      σ = Matrix.of ![![(17 / 25 : ℂ), (2 / 5 : ℂ)], ![(2 / 5 : ℂ), (8 / 25 : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, ν, Matrix.partialTraceLeft_apply, Matrix.vecMulVec_apply,
        map_div₀, map_ofNat, v₁, v₂] <;>
      norm_num
  have hσ_pos : σ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hσ_herm, fun x hx => ?_⟩
    have hquad : star x ⬝ᵥ σ *ᵥ x =
        ((Complex.normSq (x 0 + 2 * x 1) + Complex.normSq (4 * x 0 + 2 * x 1)) / 25 : ℝ) := by
      rw [hσ_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply]
      apply Complex.ext <;>
        · simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
            Complex.add_im, Complex.mul_im, Complex.div_ofNat_im, Complex.ofReal_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          norm_num; ring
    rw [hquad]
    have h1 := Complex.normSq_nonneg (x 0 + 2 * x 1)
    have h2 := Complex.normSq_nonneg (4 * x 0 + 2 * x 1)
    have hne : Complex.normSq (x 0 + 2 * x 1) + Complex.normSq (4 * x 0 + 2 * x 1) ≠ 0 := by
      intro hsum
      have hz1 : x 0 + 2 * x 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hz2 : 4 * x 0 + 2 * x 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hx0 : x 0 = 0 := by linear_combination (hz2 - hz1) / 3
      have hx1 : x 1 = 0 := by linear_combination (hz1 - hx0) / 2
      exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])
    exact Complex.zero_lt_real.mpr
      (div_pos (lt_of_le_of_ne (add_nonneg h1 h2) hne.symm) (by norm_num))
  have hρ_nonscalar : ∀ c : ℂ, ρ ≠ c • 1 := by
    intro c hc
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    rw [hρ_eq] at h00 h11; simp at h00 h11; norm_num [← h00] at h11
  have hσ_nonscalar : ∀ c : ℂ, σ ≠ c • 1 := by
    intro c hc
    have h01 := congrFun (congrFun hc 0) 1
    rw [hσ_eq] at h01; simp at h01
  have hmod_nontrivial : ∃ t : ℝ, modularUnitary ρ t ≠ 1 := by
    by_contra! h_all
    have hinv : ∀ t : ℝ,
        Matrix.unitaryChannel (modularUnitary ρ t) (Matrix.single 0 1 (1 : ℂ)) =
          Matrix.single 0 1 (1 : ℂ) := fun t => by simp [h_all t]
    have hcomm := commute_of_modularUnitary_inv hρ_pos hinv
    have e01 := congrFun (congrFun hcomm 0) 1
    rw [hρ_eq] at e01
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e01
    norm_num at e01
  have hcomm_all : ∀ B_mat : Matrix (Fin 2) (Fin 2) ℂ,
      ρ * Matrix.partialTraceRight (ν * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B_mat)) =
        Matrix.partialTraceRight (ν * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B_mat)) * ρ := by
    intro B_mat; rw [hρ_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        map_div₀, map_ofNat, ν, v₁, v₂] <;>
      ring
  rcases cor5_13_hsAdjoint_positive_tracePreserving ν hν_pos ρ hρ_pos rfl σ hσ_pos rfl with
    ⟨hFstar_pos, hFstar_tp, _, hGstar_pos, hGstar_tp, _⟩
  refine ⟨hν_pos, hν_tr, hρ_pos, hσ_pos, hρ_nonscalar, hσ_nonscalar, hmod_nontrivial,
    ?_, ?_, ?_, ?_, ⟨hFstar_pos, hFstar_tp, hGstar_pos, hGstar_tp⟩⟩
  · intro A B ζ
    have hstar : ∃ F_hom : A ⟶ B, IsXConditional ζ F_hom ∧ IsStarPreserving F_hom :=
      ((lemma5_1_necessaryConditionalY ν hν_pos.isHermitian hν_tr ρ hρ_pos rfl).1).mpr hcomm_all
    exact ⟨(thm5_3_exists_positiveConditionalY_iff ν hν_pos hν_tr ρ hρ_pos rfl).mpr hstar, hstar⟩
  · intro B_mat
    exact matrixConditionalYLin_eq_acausalConditionalLin_of_mem_domain
      ν hν_pos.isHermitian ρ hρ_pos rfl B_mat (mem_conditionalDomainRight.mpr (hcomm_all B_mat))
  · refine ⟨Matrix.single 0 0 (1 : ℂ), ?_⟩
    rw [mem_conditionalDomainLeft, hσ_eq]
    intro hcomm
    have e01 := congrFun (congrFun hcomm 0) 1
    simp [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_div₀, map_ofNat,
      ν, v₁, v₂] at e01
    norm_num at e01
  · exact cor5_13_restriction_positive_unital ν hν_pos ρ hρ_pos rfl σ hσ_pos rfl

end Papers.arxiv_2102_01529
