module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2107_11939.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Stationary Belief Convergence, 3-State Jordan Canonical Forms, and Lemma 4

Perron–Frobenius convergence of passive belief trajectories for arbitrary finite state spaces
(`eq:limDist`, Section 2.1), Jordan canonical form classification for primitive $3 \times 3$
row-stochastic transition matrices (Section 4.1), and the three-case functional form of the
$k$-step expected active reward $h(k) = \omega \mathbf{P}^k B'$ (Lemma 4 / `lemma:kStepForm`,
Section 4.2 and e-companion `proof:lmaKR`).

## Main declarations
- `existsUnique_stationaryBelief`, `existsUnique_beliefUpdate_fixedPt`,
  `tendsto_beliefUpdatePow_stationary`, `tendsto_beliefUpdatePow_atTop`: unique strictly positive
  stationary belief distribution $\bar\omega$ and convergence $\mathcal{T}^k(\omega) \to \bar\omega$
  for primitive row-stochastic matrices.
- `jordanForm1`, `jordanForm2`, `jordanForm1_pow`, `jordanForm2_pow`: the two $3 \times 3$
  Jordan canonical forms $J_{(1)}, J_{(2)}$ and their closed-form $k$-th powers.
- `charpoly_eq_X_sub_one_mul_quad`, `jordanForm_trichotomy`: Perron–Frobenius spectral gap
  factorization of `P.charpoly` and complete 3-case Jordan canonical form classification for
  primitive $3 \times 3$ row-stochastic matrices.
- `kStepReward`, `kStepReward_form_of_real_diag`, `kStepReward_form_of_jordan2`,
  `kStepReward_form_of_complex_conj`, `kStepReward_trichotomy`: Lemma 4 (`lemma:kStepForm`).

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 2.1
  (`eq:limDist`), Section 4.1 (`def: 1st Jordan form`, `def: 2nd Jordan form`, `eq:jordanPower`),
  Section 4.2 (`lemma:kStepForm`), and e-companion (`proof:lmaKR`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity Filter Polynomial
open scoped Matrix NNReal Topology

/-! ### Part 1: Stationary Belief Distribution and Convergence (`eq:limDist`, Section 2.1) -/

section StationaryBelief

variable {K : ℕ}

/-- Every fixed point of `beliefUpdate P hP` for an irreducible row-stochastic matrix `P` has
strictly positive weights. -/
lemma beliefUpdate_fixedPt_weights_pos {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (hirr : P.IsIrreducible)
    {π : StdSimplex ℝ (Fin K)} (hπ : beliefUpdate P hP π = π) (i : Fin K) :
    0 < π.weights i := by
  have hπP : (π.weights : Fin K → ℝ) ᵥ* P = (π.weights : Fin K → ℝ) := by
    simpa [beliefUpdate_weights_fun] using
      congrArg (fun ω : StdSimplex ℝ (Fin K) ↦ (ω.weights : Fin K → ℝ)) hπ
  have hne : (π.weights : Fin K → ℝ) ≠ 0 := fun h0 ↦ by
    have hsum := π.total_of_fintype; simp [h0] at hsum
  have hT : Pᵀ *ᵥ (π.weights : Fin K → ℝ) = (1 : ℝ) • (π.weights : Fin K → ℝ) := by
    rw [Matrix.mulVec_transpose, one_smul, hπP]
  exact hirr.transpose.pos_of_mulVec_eq_smul (fun j ↦ π.weights_nonneg j) hne hT i

variable [NeZero K]

/-- For a primitive row-stochastic transition matrix `P` on `Fin K`, there exists a unique
strictly positive stationary belief distribution `π ∈ StdSimplex ℝ (Fin K)` satisfying
`beliefUpdate P hP π = π` (`eq:limDist`). -/
theorem existsUnique_stationaryBelief (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (hprim : P.IsPrimitive) :
    ∃! π : StdSimplex ℝ (Fin K), (∀ i, 0 < π.weights i) ∧ beliefUpdate P hP π = π := by
  obtain ⟨v, ⟨hv_pos, hv_sum, hvP⟩, hv_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hprim.isIrreducible
  refine ⟨mkBelief v (fun i ↦ (hv_pos i).le) hv_sum, ⟨hv_pos, ?_⟩, ?_⟩
  · ext j
    simpa [beliefUpdate_weights, mkBelief_weights, Matrix.vecMul, dotProduct] using congrFun hvP j
  · rintro π' ⟨hπ'_pos, hπ'_fix⟩
    have hπ'P : (π'.weights : Fin K → ℝ) ᵥ* P = (π'.weights : Fin K → ℝ) := by
      simpa [beliefUpdate_weights_fun] using
        congrArg (fun ω : StdSimplex ℝ (Fin K) ↦ (ω.weights : Fin K → ℝ)) hπ'_fix
    have hv_eq : (π'.weights : Fin K → ℝ) = v :=
      hv_uniq (π'.weights : Fin K → ℝ) ⟨hπ'_pos, π'.total_of_fintype, hπ'P⟩
    ext j; exact congrFun hv_eq j

/-- Every primitive row-stochastic transition matrix `P` has a unique fixed point
`π ∈ StdSimplex ℝ (Fin K)` under `beliefUpdate P hP`. -/
theorem existsUnique_beliefUpdate_fixedPt (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (hprim : P.IsPrimitive) :
    ∃! π : StdSimplex ℝ (Fin K), beliefUpdate P hP π = π := by
  obtain ⟨π, ⟨_, hπ⟩, huniq⟩ := existsUnique_stationaryBelief P hP hprim
  exact ⟨π, hπ, fun π' hπ' ↦
    huniq π' ⟨beliefUpdate_fixedPt_weights_pos hP hprim.isIrreducible hπ', hπ'⟩⟩

/-- For a primitive row-stochastic matrix `P` with stationary belief `π`, the $k$-step passive
belief weights `((beliefUpdatePow P hP k ω).weights : Fin K → ℝ)` converge to `π.weights` for any
initial belief `ω` (`eq:limDist`). -/
theorem tendsto_beliefUpdatePow_stationary (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (hprim : P.IsPrimitive)
    {π : StdSimplex ℝ (Fin K)} (hπ : beliefUpdate P hP π = π) (ω : StdSimplex ℝ (Fin K)) :
    Tendsto (fun k : ℕ ↦ ((beliefUpdatePow P hP k ω).weights : Fin K → ℝ))
      atTop (𝓝 (π.weights : Fin K → ℝ)) := by
  obtain ⟨hirr, hper⟩ := Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim
  have hπ_pos : ∀ i, 0 < π.weights i := beliefUpdate_fixedPt_weights_pos hP hirr hπ
  have hπP : (π.weights : Fin K → ℝ) ᵥ* P = (π.weights : Fin K → ℝ) := by
    simpa [beliefUpdate_weights_fun] using
      congrArg (fun x : StdSimplex ℝ (Fin K) ↦ (x.weights : Fin K → ℝ)) hπ
  have hpow := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    hP hirr hper hπ_pos π.total_of_fintype hπP
  have hcont : Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ (ω.weights : Fin K → ℝ) ᵥ* M := by
    refine continuous_pi fun j ↦ ?_
    change Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ ∑ i : Fin K, ω.weights i * M i j
    fun_prop
  have hlim : (ω.weights : Fin K → ℝ) ᵥ*
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (π.weights : Fin K → ℝ) = (π.weights : Fin K → ℝ) := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul,
      ω.total_of_fintype]
  change Tendsto (fun k : ℕ ↦ (ω.weights : Fin K → ℝ) ᵥ* P ^ k) atTop
    (𝓝 (π.weights : Fin K → ℝ))
  rw [← hlim]
  exact (hcont.tendsto _).comp hpow

/-- Convergence of the $k$-step passive belief trajectory `beliefUpdatePow P hP k ω` to the
stationary belief `π` in the simplex topology on `StdSimplex ℝ (Fin K)` (`eq:limDist`). -/
theorem tendsto_beliefUpdatePow_atTop (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (hprim : P.IsPrimitive)
    {π : StdSimplex ℝ (Fin K)} (hπ : beliefUpdate P hP π = π) (ω : StdSimplex ℝ (Fin K)) :
    Tendsto (fun k : ℕ ↦ beliefUpdatePow P hP k ω) atTop (𝓝 π) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).tendsto_nhds_iff.mpr
    (tendsto_beliefUpdatePow_stationary P hP hprim hπ ω)

end StationaryBelief

/-! ### Part 2: Jordan Canonical Forms for $K = 3$ Primitive Matrices (Section 4.1) -/

section JordanForms

/-- First $3 \times 3$ Jordan canonical form $J_{(1)} = \mathrm{diag}(1, \mu_1,
\mu_2)$ (`def: 1st Jordan form`). -/
def jordanForm1 {R : Type*} [Zero R] [One R] (μ₁ μ₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => μ₁ | 2, 2 => μ₂ | _, _ => 0

/-- Second $3 \times 3$ Jordan canonical form $J_{(2)}$ with simple eigenvalue $1$ and a
$2 \times 2$ Jordan block for $\mu_1$ (`def: 2nd Jordan form`). -/
def jordanForm2 {R : Type*} [Zero R] [One R] (μ₁ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => μ₁ | 1, 2 => 1 | 2, 2 => μ₁ | _, _ => 0

/-- Closed-form $k$-th power of $J_{(1)}$ (`eq:jordanPower`, Case 1 and Case 3). -/
theorem jordanForm1_pow {R : Type*} [CommSemiring R] (μ₁ μ₂ : R) (k : ℕ) :
    (jordanForm1 μ₁ μ₂) ^ k = jordanForm1 (μ₁ ^ k) (μ₂ ^ k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [jordanForm1]
  | succ k ih =>
      rw [pow_succ, ih]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jordanForm1, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]

/-- Closed-form $k$-th power of $J_{(2)}$, valid for all $k \in \mathbb{N}$ and all $\mu_1$
including $\mu_1 = 0$ (`eq:jordanPower`, Case 2). -/
theorem jordanForm2_pow {R : Type*} [CommSemiring R] (μ₁ : R) (k : ℕ) :
    (jordanForm2 μ₁) ^ k = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => μ₁ ^ k | 1, 2 => (k : R) * μ₁ ^ (k - 1)
      | 2, 2 => μ₁ ^ k | _, _ => 0 := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [jordanForm2]
  | succ k ih =>
      have h12 : μ₁ ^ k + (k : R) * μ₁ ^ (k - 1) * μ₁ = ((k : R) + 1) * μ₁ ^ k := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
      rw [pow_succ, ih]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jordanForm2, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, h12]

/-- Build a $3 \times 3$ matrix from three column vectors. -/
private def colMatrix {K : Type*} (v₀ v₁ v₂ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match j with | 0 => v₀ i | 1 => v₁ i | 2 => v₂ i

private lemma colMatrix_mulVec {K : Type*} [CommSemiring K] (v₀ v₁ v₂ c : Fin 3 → K) :
    colMatrix v₀ v₁ v₂ *ᵥ c = c 0 • v₀ + c 1 • v₁ + c 2 • v₂ := by
  ext i; simp [colMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma isUnit_colMatrix_of_linearIndependent {K : Type*} [Field K]
    {v₀ v₁ v₂ : Fin 3 → K}
    (hli : ∀ c₀ c₁ c₂ : K, c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) :
    IsUnit (colMatrix v₀ v₁ v₂) := by
  by_contra hnot
  have hmem : (0 : K) ∈ spectrum K (colMatrix v₀ v₁ v₂) := by
    rw [spectrum.mem_iff, map_zero, zero_sub]
    exact fun h ↦ hnot (by simpa using h.neg)
  obtain ⟨c, hc0, hmul⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  rw [colMatrix_mulVec, zero_smul] at hmul
  obtain ⟨h0, h1, h2⟩ := hli (c 0) (c 1) (c 2) hmul
  exact hc0 (by ext j; fin_cases j <;> assumption)

private lemma mul_colMatrix_eq_jordanForm1 {K : Type*} [CommRing K] {A : Matrix (Fin 3) (Fin 3) K}
    {v₀ v₁ v₂ : Fin 3 → K} {μ₁ μ₂ : K}
    (h0 : A *ᵥ v₀ = v₀) (h1 : A *ᵥ v₁ = μ₁ • v₁) (h2 : A *ᵥ v₂ = μ₂ • v₂) :
    A * colMatrix v₀ v₁ v₂ = colMatrix v₀ v₁ v₂ * jordanForm1 μ₁ μ₂ := by
  ext i j; fin_cases j
  · simpa [colMatrix, jordanForm1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using congrFun h0 i
  · simpa [colMatrix, jordanForm1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, mul_comm] using congrFun h1 i
  · simpa [colMatrix, jordanForm1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, mul_comm] using congrFun h2 i

private lemma mul_colMatrix_eq_jordanForm2 {K : Type*} [CommRing K] {A : Matrix (Fin 3) (Fin 3) K}
    {v₀ v₁ v₂ : Fin 3 → K} {μ : K}
    (h0 : A *ᵥ v₀ = v₀) (h1 : A *ᵥ v₁ = μ • v₁) (h2 : A *ᵥ v₂ = v₁ + μ • v₂) :
    A * colMatrix v₀ v₁ v₂ = colMatrix v₀ v₁ v₂ * jordanForm2 μ := by
  ext i j; fin_cases j
  · simpa [colMatrix, jordanForm2, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using congrFun h0 i
  · simpa [colMatrix, jordanForm2, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, mul_comm] using congrFun h1 i
  · simpa [colMatrix, jordanForm2, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, mul_comm] using congrFun h2 i

private lemma eq_mul_mul_inv_of_mul_eq {K : Type*} [Field K] {A Q J : Matrix (Fin 3) (Fin 3) K}
    (hQ : IsUnit Q) (hAQ : A * Q = Q * J) : A = Q * J * Q⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  calc
    A = A * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
    _ = (A * Q) * Q⁻¹ := (Matrix.mul_assoc A Q Q⁻¹).symm
    _ = Q * J * Q⁻¹ := by rw [hAQ]

private lemma conj_pow_eq {K : Type*} [Field K] {Q J : Matrix (Fin 3) (Fin 3) K}
    (hQ : IsUnit Q) (k : ℕ) : (Q * J * Q⁻¹) ^ k = Q * J ^ k * Q⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv Q hdet]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        Q * J ^ k * Q⁻¹ * (Q * J * Q⁻¹)
          = Q * J ^ k * ((Q⁻¹ * Q) * J) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Q * (J ^ k * J) * Q⁻¹ := by
            rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]; simp only [Matrix.mul_assoc]

private lemma sub_smul_one_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) (v : Fin 3 → ℝ) :
    (A - μ • 1) *ᵥ v = A *ᵥ v - μ • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma commute_sub_one_sub_smul (P : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) :
    (P - μ • 1) * (P - 1) = (P - 1) * (P - μ • 1) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- Eigenvectors corresponding to three pairwise distinct eigenvalues are linearly independent. -/
private lemma linearIndependent_eigenvectors_three {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} {v₀ v₁ v₂ : Fin 3 → K} {μ₀ μ₁ μ₂ : K}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h0 : A *ᵥ v₀ = μ₀ • v₀) (h1 : A *ᵥ v₁ = μ₁ • v₁) (h2 : A *ᵥ v₂ = μ₂ • v₂)
    (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂) (h12 : μ₁ ≠ μ₂)
    (c₀ c₁ c₂ : K) (hsum : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hstep1 : (c₁ * (μ₁ - μ₀)) • v₁ + (c₂ * (μ₂ - μ₀)) • v₂ = 0 := by
    have hA := congrArg (fun w ↦ A *ᵥ w - μ₀ • w) hsum
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1, h2, smul_add, smul_smul,
      Matrix.mulVec_zero, smul_zero, sub_self] at hA
    ext i; have hi := congrFun hA i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hstep2 : (c₂ * (μ₂ - μ₀) * (μ₂ - μ₁)) • v₂ = 0 := by
    have hA := congrArg (fun w ↦ A *ᵥ w - μ₁ • w) hstep1
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2, smul_add, smul_smul,
      Matrix.mulVec_zero, smul_zero, sub_self] at hA
    ext i; have hi := congrFun hA i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hc₂ : c₂ = 0 := by
    have hmul0 := (smul_eq_zero.mp hstep2).resolve_right hv₂
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right
      (sub_ne_zero.mpr h12.symm))).resolve_right (sub_ne_zero.mpr h02.symm)
  rw [hc₂, zero_mul, zero_smul, add_zero] at hstep1
  have hc₁ : c₁ = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hstep1).resolve_right hv₁)).resolve_right
      (sub_ne_zero.mpr h01.symm)
  simp only [hc₁, hc₂, zero_smul, add_zero] at hsum
  exact ⟨(smul_eq_zero.mp hsum).resolve_right hv₀, hc₁, hc₂⟩

/-- **Characteristic polynomial factorization and Perron–Frobenius spectral gap ($K = 3$):**
For any primitive $3 \times 3$ row-stochastic matrix `P`, `P.charpoly` factors as
$(X - 1)(X^2 - sX + p)$ where $1$ is not a root of the quadratic factor ($1 - s + p \neq 0$)
and every complex root $\mu$ of $\mu^2 - s\mu + p = 0$ satisfies $\|\mu\| < 1$. -/
theorem charpoly_eq_X_sub_one_mul_quad (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive) :
    ∃ s p : ℝ,
      P.charpoly = (X - 1) * (X ^ 2 - C s * X + C p) ∧
      (1 : ℝ) - s + p ≠ 0 ∧
      ∀ μ : ℂ, μ ^ 2 - (s : ℂ) * μ + (p : ℂ) = 0 → ‖μ‖ < 1 := by
  have hP1 : P *ᵥ (1 : Fin 3 → ℝ) = (1 : ℝ) • (1 : Fin 3 → ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.sum_row_of_mem_rowStochastic hP i]
  have hrm : P.charpoly.rootMultiplicity 1 = 1 :=
    hprim.isIrreducible.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hP1
  have hmon : P.charpoly.Monic := Matrix.charpoly_monic P
  have hne0 : P.charpoly ≠ 0 := hmon.ne_zero
  have hdeg : P.charpoly.natDegree = 3 := by simp
  have hdvd : (X - C (1 : ℝ)) ∣ P.charpoly := by
    simpa using (Polynomial.le_rootMultiplicity_iff hne0 (a := (1 : ℝ)) (n := 1)).mp (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [map_one] at hq
  have hX1_mon : (X - (1 : ℝ[X])).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℝ)
  have hq_mon : q.Monic := Polynomial.Monic.of_mul_monic_left hX1_mon (hq ▸ hmon)
  have hq_deg : q.natDegree = 2 := by
    have hX1_deg : (X - (1 : ℝ[X])).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
    have hmul_deg : P.charpoly.natDegree = (X - (1 : ℝ[X])).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hX1_mon.ne_zero hq_mon.ne_zero]
    omega
  let s : ℝ := -(q.coeff 1)
  let p : ℝ := q.coeff 0
  have hq_eq : q = X ^ 2 - C s * X + C p := by
    ext n
    match n with
    | 0 => simp [p]
    | 1 => simp [s]
    | 2 =>
        have hlc : q.coeff 2 = 1 := by rw [← hq_deg]; exact hq_mon.leadingCoeff
        simp [hlc]
    | n + 3 =>
        have h0 : q.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0, Polynomial.coeff_X_pow]
  have hfactor : P.charpoly = (X - 1) * (X ^ 2 - C s * X + C p) := by rw [hq, hq_eq]
  have hnot1 : (1 : ℝ) - s + p ≠ 0 := by
    intro hzero
    have hroot : q.IsRoot 1 := by rw [Polynomial.IsRoot, hq_eq]; simp [hzero]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hle2 : 2 ≤ P.charpoly.rootMultiplicity 1 :=
      (Polynomial.le_rootMultiplicity_iff hne0).mpr ⟨r, by rw [hq, hr, map_one]; ring⟩
    omega
  refine ⟨s, p, hfactor, hnot1, fun μ hμ ↦ ?_⟩
  have hμ_ne : μ ≠ (1 : ℝ) := by
    intro heq; rw [heq] at hμ
    have hcoe : (((1 : ℝ) - s + p : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
      simp only [Complex.ofReal_one, one_pow, mul_one] at hμ; exact hμ
    exact hnot1 (Complex.ofReal_eq_zero.mp hcoe)
  have hroot : (P.map ((↑) : ℝ → ℂ)).charpoly.IsRoot μ := by
    have hmap : P.map ((↑) : ℝ → ℂ) = P.map Complex.ofRealHom := rfl
    rw [Polynomial.IsRoot, hmap, Matrix.charpoly_map, hfactor]; simp [hμ]
  exact hprim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one) hP1
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) hμ_ne

/-- Case 1 (distinct real roots, discriminant `s^2 - 4p > 0`). -/
private lemma jordanForm_case1_of_disc_pos {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP1 : P *ᵥ (1 : Fin 3 → ℝ) = 1) {s p : ℝ}
    (hchar : P.charpoly = (X - 1) * (X ^ 2 - C s * X + C p))
    (hbound : ∀ μ : ℂ, μ ^ 2 - (s : ℂ) * μ + (p : ℂ) = 0 → ‖μ‖ < 1)
    (hΔ : 0 < s ^ 2 - 4 * p) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ₁ μ₂ : ℝ),
      IsUnit Q ∧ |μ₁| < 1 ∧ |μ₂| < 1 ∧ P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹ := by
  let δ : ℝ := Real.sqrt (s ^ 2 - 4 * p)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ
  have hδ_sq : δ ^ 2 = s ^ 2 - 4 * p := Real.sq_sqrt hΔ.le
  let μ₁ : ℝ := (s + δ) / 2
  let μ₂ : ℝ := (s - δ) / 2
  have hμ₁_eq : μ₁ ^ 2 - s * μ₁ + p = 0 := by dsimp only [μ₁]; linear_combination hδ_sq / 4
  have hμ₂_eq : μ₂ ^ 2 - s * μ₂ + p = 0 := by dsimp only [μ₂]; linear_combination hδ_sq / 4
  have hμ₁_abs : |μ₁| < 1 := by
    simpa [Complex.norm_real] using hbound μ₁ (by exact_mod_cast hμ₁_eq)
  have hμ₂_abs : |μ₂| < 1 := by
    simpa [Complex.norm_real] using hbound μ₂ (by exact_mod_cast hμ₂_eq)
  obtain ⟨v₁, hv₁0, hv₁⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    ((Matrix.mem_spectrum_iff_isRoot_charpoly (r := μ₁)).mpr
      (by rw [Polynomial.IsRoot, hchar]; simp [hμ₁_eq]))
  obtain ⟨v₂, hv₂0, hv₂⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    ((Matrix.mem_spectrum_iff_isRoot_charpoly (r := μ₂)).mpr
      (by rw [Polynomial.IsRoot, hchar]; simp [hμ₂_eq]))
  have hQ_unit : IsUnit (colMatrix (1 : Fin 3 → ℝ) v₁ v₂) :=
    isUnit_colMatrix_of_linearIndependent (linearIndependent_eigenvectors_three (μ₀ := (1 : ℝ))
      (fun h ↦ one_ne_zero (congrFun h 0)) hv₁0 hv₂0 (by simpa using hP1) hv₁ hv₂
      (fun h ↦ by linarith [(abs_lt.mp hμ₁_abs).2])
      (fun h ↦ by linarith [(abs_lt.mp hμ₂_abs).2]) (by dsimp only [μ₁, μ₂]; linarith))
  exact ⟨colMatrix 1 v₁ v₂, μ₁, μ₂, hQ_unit, hμ₁_abs, hμ₂_abs,
    eq_mul_mul_inv_of_mul_eq hQ_unit (mul_colMatrix_eq_jordanForm1 hP1 hv₁ hv₂)⟩

/-- Case 1 (repeated real root, `s^2 - 4p = 0`, minimal polynomial `(X - 1)(X - μ)`). -/
private lemma jordanForm_case1_of_disc_zero_annihil {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hirr : P.IsIrreducible) (hP1 : P *ᵥ (1 : Fin 3 → ℝ) = 1) {μ : ℝ}
    (hμ_abs : |μ| < 1) (hann : (P - 1) * (P - μ • 1) = 0) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ₁ μ₂ : ℝ),
      IsUnit Q ∧ |μ₁| < 1 ∧ |μ₂| < 1 ∧ P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹ := by
  let v₁ : Fin 3 → ℝ := (P - 1) *ᵥ Pi.single 0 (1 : ℝ)
  let v₂ : Fin 3 → ℝ := (P - 1) *ᵥ Pi.single 1 (1 : ℝ)
  have hPv₁ : P *ᵥ v₁ = μ • v₁ := by
    have h0 : (P - μ • 1) *ᵥ v₁ = 0 := by
      dsimp only [v₁]
      rw [Matrix.mulVec_mulVec, commute_sub_one_sub_smul, hann, Matrix.zero_mulVec]
    rwa [sub_smul_one_mulVec, sub_eq_zero] at h0
  have hPv₂ : P *ᵥ v₂ = μ • v₂ := by
    have h0 : (P - μ • 1) *ᵥ v₂ = 0 := by
      dsimp only [v₂]
      rw [Matrix.mulVec_mulVec, commute_sub_one_sub_smul, hann, Matrix.zero_mulVec]
    rwa [sub_smul_one_mulVec, sub_eq_zero] at h0
  have hQ_unit : IsUnit (colMatrix (1 : Fin 3 → ℝ) v₁ v₂) := by
    refine isUnit_colMatrix_of_linearIndependent fun c₀ c₁ c₂ hsum ↦ ?_
    have hc₀ : c₀ = 0 := by
      have hA := congrArg (fun w ↦ (P - μ • 1) *ᵥ w) hsum
      have h1sub : (P - μ • 1) *ᵥ (1 : Fin 3 → ℝ) = (1 - μ) • (1 : Fin 3 → ℝ) := by
        rw [sub_smul_one_mulVec, hP1, sub_smul, one_smul]
      have hv₁0 : (P - μ • 1) *ᵥ v₁ = 0 := by rw [sub_smul_one_mulVec, hPv₁, sub_self]
      have hv₂0 : (P - μ • 1) *ᵥ v₂ = 0 := by rw [sub_smul_one_mulVec, hPv₂, sub_self]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1sub, hv₁0, hv₂0, smul_zero, add_zero,
        Matrix.mulVec_zero, smul_smul] at hA
      have h0 := congrFun hA 0
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by linarith [(abs_lt.mp hμ_abs).2])
    rw [hc₀, zero_smul, zero_add] at hsum
    have hker : P *ᵥ (c₁ • Pi.single 0 (1 : ℝ) + c₂ • Pi.single 1 (1 : ℝ)) =
        (1 : ℝ) • (c₁ • Pi.single 0 (1 : ℝ) + c₂ • Pi.single 1 (1 : ℝ)) := by
      have hsub : (P - 1) *ᵥ (c₁ • Pi.single 0 (1 : ℝ) + c₂ • Pi.single 1 (1 : ℝ)) = 0 := by
        simpa [v₁, v₂, Matrix.mulVec_add, Matrix.mulVec_smul] using hsum
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
      simpa using hsub
    obtain ⟨t, ht⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul (v := 1) (r := 1)
      (fun _ ↦ zero_lt_one) (by simpa using hP1) hker
    have ht0 : t = 0 := by simpa using (congrFun ht 2).symm
    have hc₁ : c₁ = 0 := by simpa [ht0] using congrFun ht 0
    have hc₂ : c₂ = 0 := by simpa [ht0] using congrFun ht 1
    exact ⟨hc₀, hc₁, hc₂⟩
  exact ⟨colMatrix 1 v₁ v₂, μ, μ, hQ_unit, hμ_abs, hμ_abs,
    eq_mul_mul_inv_of_mul_eq hQ_unit (mul_colMatrix_eq_jordanForm1 hP1 hPv₁ hPv₂)⟩

/-- Case 2 (repeated real root, `s^2 - 4p = 0`, non-trivial $2 \times 2$ Jordan block). -/
private lemma jordanForm_case2_of_disc_zero_not_annihil {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP1 : P *ᵥ (1 : Fin 3 → ℝ) = 1) {μ : ℝ}
    (hμ_abs : |μ| < 1) (hch : (P - 1) * (P - μ • 1) ^ 2 = 0)
    (hne : (P - 1) * (P - μ • 1) ≠ 0) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ), IsUnit Q ∧ P = Q * jordanForm2 μ * Q⁻¹ := by
  have hex : ∃ i j : Fin 3, ((P - 1) * (P - μ • 1)) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext i j; exact hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let u : Fin 3 → ℝ := Pi.single j₀ (1 : ℝ)
  let v₁ : Fin 3 → ℝ := ((P - 1) * (P - μ • 1)) *ᵥ u
  let v₂ : Fin 3 → ℝ := (P - 1) *ᵥ u
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦
    hij (by simpa [v₁, u, Matrix.mulVec, dotProduct] using congrFun h0 i₀)
  have hsub₁ : (P - μ • 1) *ᵥ v₁ = 0 := by
    dsimp only [v₁]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, commute_sub_one_sub_smul,
      Matrix.mul_assoc, ← sq, hch, Matrix.zero_mulVec]
  have hPv₁ : P *ᵥ v₁ = μ • v₁ := by rwa [sub_smul_one_mulVec, sub_eq_zero] at hsub₁
  have hsub₂ : (P - μ • 1) *ᵥ v₂ = v₁ := by
    dsimp only [v₁, v₂]; rw [Matrix.mulVec_mulVec, commute_sub_one_sub_smul]
  have hPv₂ : P *ᵥ v₂ = v₁ + μ • v₂ := by rwa [sub_smul_one_mulVec, sub_eq_iff_eq_add] at hsub₂
  have hQ_unit : IsUnit (colMatrix (1 : Fin 3 → ℝ) v₁ v₂) := by
    refine isUnit_colMatrix_of_linearIndependent fun c₀ c₁ c₂ hsum ↦ ?_
    have h1sub : (P - μ • 1) *ᵥ (1 : Fin 3 → ℝ) = (1 - μ) • (1 : Fin 3 → ℝ) := by
      rw [sub_smul_one_mulVec, hP1, sub_smul, one_smul]
    have hA1 := congrArg (fun w ↦ (P - μ • 1) *ᵥ w) hsum
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1sub, hsub₁, hsub₂, smul_zero, add_zero,
      Matrix.mulVec_zero, smul_smul] at hA1
    have hA2 := congrArg (fun w ↦ (P - μ • 1) *ᵥ w) hA1
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1sub, hsub₁, smul_zero, add_zero,
      Matrix.mulVec_zero, smul_smul] at hA2
    have hc₀ : c₀ = 0 := by
      have h0 := congrFun hA2 0
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
      have h1l : 1 - μ ≠ 0 := by linarith [(abs_lt.mp hμ_abs).2]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h1l)).resolve_right h1l
    rw [hc₀, zero_mul, zero_smul, zero_add] at hA1
    have hc₂ : c₂ = 0 := (smul_eq_zero.mp hA1).resolve_right hv₁0
    simp only [hc₀, hc₂, zero_smul, zero_add, add_zero] at hsum
    exact ⟨hc₀, (smul_eq_zero.mp hsum).resolve_right hv₁0, hc₂⟩
  exact ⟨colMatrix 1 v₁ v₂, hQ_unit,
    eq_mul_mul_inv_of_mul_eq hQ_unit (mul_colMatrix_eq_jordanForm2 hP1 hPv₁ hPv₂)⟩

/-- Case 3 (complex conjugate eigenvalues, discriminant `s^2 - 4p < 0`). -/
private lemma jordanForm_case3_of_disc_neg {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP1 : P *ᵥ (1 : Fin 3 → ℝ) = 1) {s p : ℝ}
    (hchar : P.charpoly = (X - 1) * (X ^ 2 - C s * X + C p))
    (hbound : ∀ μ : ℂ, μ ^ 2 - (s : ℂ) * μ + (p : ℂ) = 0 → ‖μ‖ < 1)
    (hΔ : s ^ 2 - 4 * p < 0) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ : ℂ),
      IsUnit Q ∧ 0 < μ₁.im ∧ ‖μ₁‖ < 1 ∧
      P.map ((↑) : ℝ → ℂ) = Q * jordanForm1 μ₁ (star μ₁) * Q⁻¹ := by
  let γ : ℝ := Real.sqrt (4 * p - s ^ 2) / 2
  have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have hγ_sq : γ ^ 2 = (4 * p - s ^ 2) / 4 := by
    dsimp only [γ]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  let μ₁ : ℂ := ⟨s / 2, γ⟩
  have hμ₁_im : 0 < μ₁.im := hγ_pos
  have hμ₁_eq : μ₁ ^ 2 - (s : ℂ) * μ₁ + (p : ℂ) = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, μ₁]
      linear_combination -hγ_sq
    · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, μ₁]
      ring
  have hspec₁ : μ₁ ∈ spectrum ℂ (P.map ((↑) : ℝ → ℂ)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
    have hmap : P.map ((↑) : ℝ → ℂ) = P.map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map, hchar]; simp [hμ₁_eq]
  obtain ⟨q₁, hq₁0, hq₁⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec₁
  let q₂ : Fin 3 → ℂ := star q₁
  have hq₂0 : q₂ ≠ 0 := fun h ↦ hq₁0 (by simpa [q₂] using congrArg star h)
  have hq₂ : P.map ((↑) : ℝ → ℂ) *ᵥ q₂ = star μ₁ • q₂ := by
    ext i
    simpa [q₂, Matrix.mulVec, dotProduct, star_sum, Complex.star_def] using
      congrArg star (congrFun hq₁ i)
  have hPC1 : P.map ((↑) : ℝ → ℂ) *ᵥ (1 : Fin 3 → ℂ) = (1 : Fin 3 → ℂ) := by
    ext i; simpa [Matrix.mulVec, dotProduct] using congrArg ((↑) : ℝ → ℂ) (congrFun hP1 i)
  have hQ_unit : IsUnit (colMatrix (1 : Fin 3 → ℂ) q₁ q₂) :=
    isUnit_colMatrix_of_linearIndependent (linearIndependent_eigenvectors_three (μ₀ := (1 : ℂ))
      (fun h ↦ one_ne_zero (congrFun h 0)) hq₁0 hq₂0 (by simpa using hPC1) hq₁ hq₂
      (fun h ↦ by have him := congrArg Complex.im h; simp only [Complex.one_im] at him; linarith)
      (fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.one_im, Complex.star_def, Complex.conj_im] at him; linarith)
      (fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.star_def, Complex.conj_im] at him; linarith))
  exact ⟨colMatrix 1 q₁ q₂, μ₁, hQ_unit, hμ₁_im, hbound μ₁ hμ₁_eq,
    eq_mul_mul_inv_of_mul_eq hQ_unit (mul_colMatrix_eq_jordanForm1 hPC1 hq₁ hq₂)⟩

/-- **Jordan Canonical Form Classification for $K = 3$ Primitive Row-Stochastic Matrices
(Section 4.1):** Every primitive $3 \times 3$ row-stochastic matrix falls into one of three
canonical forms:
1. Real diagonalizable: `P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹` with `μ₁, μ₂ ∈ (-1, 1)`.
2. Non-diagonalizable real: `P = Q * jordanForm2 μ * Q⁻¹` with `μ ∈ (-1, 1)`.
3. Complex conjugate eigenvalues: `P.map (↑) = Q * jordanForm1 μ₁ (star μ₁) * Q⁻¹` with
   `0 < μ₁.im` and `‖μ₁‖ < 1`. -/
theorem jordanForm_trichotomy (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive) :
    (∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ₁ μ₂ : ℝ),
        IsUnit Q ∧ |μ₁| < 1 ∧ |μ₂| < 1 ∧ P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹) ∨
      (∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ),
        IsUnit Q ∧ |μ| < 1 ∧ P = Q * jordanForm2 μ * Q⁻¹) ∨
      (∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ : ℂ),
        IsUnit Q ∧ 0 < μ₁.im ∧ ‖μ₁‖ < 1 ∧
        P.map ((↑) : ℝ → ℂ) = Q * jordanForm1 μ₁ (star μ₁) * Q⁻¹) := by
  have hP1 : P *ᵥ (1 : Fin 3 → ℝ) = 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.sum_row_of_mem_rowStochastic hP i]
  obtain ⟨s, p, hchar, _, hbound⟩ := charpoly_eq_X_sub_one_mul_quad P hP hprim
  rcases lt_trichotomy (s ^ 2 - 4 * p) 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · exact Or.inr (Or.inr (jordanForm_case3_of_disc_neg hP1 hchar hbound hΔ_neg))
  · let μ : ℝ := s / 2
    have hp_eq : p = μ ^ 2 := by dsimp only [μ]; linarith
    have hs_eq : s = 2 * μ := by dsimp only [μ]; ring
    have hμ_abs : |μ| < 1 := by
      have hμ_eq : μ ^ 2 - s * μ + p = 0 := by rw [hp_eq, hs_eq]; ring
      simpa [Complex.norm_real] using hbound μ (by exact_mod_cast hμ_eq)
    by_cases hann : (P - 1) * (P - μ • 1) = 0
    · exact Or.inl (jordanForm_case1_of_disc_zero_annihil hprim.isIrreducible hP1 hμ_abs hann)
    · have hpoly_sq : P.charpoly = (X - 1) * (X - C μ) ^ 2 := by
        rw [hchar, hs_eq, hp_eq]
        have hquad : X ^ 2 - C (2 * μ) * X + C (μ ^ 2) = (X - C μ) ^ 2 := by
          simp only [map_mul, map_ofNat, map_pow]; ring
        rw [hquad]
      have hch : (P - 1) * (P - μ • 1) ^ 2 = 0 := by
        have haeval := Matrix.aeval_self_charpoly P
        rw [hpoly_sq] at haeval
        simpa [Algebra.algebraMap_eq_smul_one] using haeval
      obtain ⟨Q, hQ, hPQ⟩ := jordanForm_case2_of_disc_zero_not_annihil hP1 hμ_abs hch hann
      exact Or.inr (Or.inl ⟨Q, μ, hQ, hμ_abs, hPQ⟩)
  · exact Or.inl (jordanForm_case1_of_disc_pos hP1 hchar hbound hΔ_pos)

end JordanForms

/-! ### Part 3: The $k$-Step Reward Function and Lemma 4 (`lemma:kStepForm`, Section 4.2) -/

section KStepReward

/-- The $k$-step expected active reward $h(k) = \omega \mathbf{P}^k B'$ for a $3$-state arm
(Section 4.2). -/
def kStepReward (P : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ) (ω : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  (ω ᵥ* P ^ k) ⬝ᵥ B

@[simp]
lemma kStepReward_zero (P : Matrix (Fin 3) (Fin 3) ℝ) (B ω : Fin 3 → ℝ) :
    kStepReward P B ω 0 = ω ⬝ᵥ B := by
  simp [kStepReward]

lemma kStepReward_eq_immediateReward (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (B : Fin 3 → ℝ)
    (ω : StdSimplex ℝ (Fin 3)) (k : ℕ) :
    kStepReward P B (ω.weights : Fin 3 → ℝ) k =
      immediateReward B (beliefUpdatePow P hP k ω) := rfl

/-- Along any primitive $3$-state belief trajectory, the $k$-step reward converges to the
stationary expected reward `π.weights ⬝ᵥ B`. -/
theorem tendsto_kStepReward_stationary (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive)
    {π : StdSimplex ℝ (Fin 3)} (hπ : beliefUpdate P hP π = π)
    (B : Fin 3 → ℝ) (ω : StdSimplex ℝ (Fin 3)) :
    Tendsto (fun k : ℕ ↦ kStepReward P B (ω.weights : Fin 3 → ℝ) k)
      atTop (𝓝 (immediateReward B π)) :=
  ((continuous_immediateReward B).tendsto π).comp
    (tendsto_beliefUpdatePow_atTop P hP hprim hπ ω)

/-- **Lemma 4, Case 1:** If `P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹` over `ℝ`, then
`kStepReward P B ω k = a₁ * μ₁ ^ k + a₂ * μ₂ ^ k + c`. -/
theorem kStepReward_form_of_real_diag {P Q : Matrix (Fin 3) (Fin 3) ℝ} {μ₁ μ₂ : ℝ}
    (hQ : IsUnit Q) (hP : P = Q * jordanForm1 μ₁ μ₂ * Q⁻¹) (B ω : Fin 3 → ℝ) :
    ∃ a₁ a₂ c : ℝ, ∀ k : ℕ, kStepReward P B ω k = a₁ * μ₁ ^ k + a₂ * μ₂ ^ k + c := by
  let u : Fin 3 → ℝ := ω ᵥ* Q
  let v : Fin 3 → ℝ := Q⁻¹ *ᵥ B
  refine ⟨u 1 * v 1, u 2 * v 2, u 0 * v 0, fun k ↦ ?_⟩
  have hpow : P ^ k = Q * jordanForm1 (μ₁ ^ k) (μ₂ ^ k) * Q⁻¹ := by
    rw [hP, conj_pow_eq hQ, jordanForm1_pow]
  calc
    kStepReward P B ω k = (ω ᵥ* (Q * jordanForm1 (μ₁ ^ k) (μ₂ ^ k) * Q⁻¹)) ⬝ᵥ B := by
        rw [kStepReward, hpow]
    _ = ((u ᵥ* jordanForm1 (μ₁ ^ k) (μ₂ ^ k)) ᵥ* Q⁻¹) ⬝ᵥ B := by
        simp only [u, Matrix.vecMul_vecMul]
    _ = (u ᵥ* jordanForm1 (μ₁ ^ k) (μ₂ ^ k)) ⬝ᵥ v := by rw [← Matrix.dotProduct_mulVec]
    _ = u 1 * v 1 * μ₁ ^ k + u 2 * v 2 * μ₂ ^ k + u 0 * v 0 := by
        simp only [dotProduct, Matrix.vecMul, jordanForm1, Matrix.of_apply, Fin.sum_univ_three]
        ring

/-- **Lemma 4, Case 2:** If `P = Q * jordanForm2 μ₁ * Q⁻¹` over `ℝ`, then
`kStepReward P B ω k = a * μ₁ ^ k + c * k * μ₁ ^ (k - 1) + d`. -/
theorem kStepReward_form_of_jordan2 {P Q : Matrix (Fin 3) (Fin 3) ℝ} {μ₁ : ℝ}
    (hQ : IsUnit Q) (hP : P = Q * jordanForm2 μ₁ * Q⁻¹) (B ω : Fin 3 → ℝ) :
    ∃ a c d : ℝ, ∀ k : ℕ, kStepReward P B ω k = a * μ₁ ^ k + c * (k : ℝ) * μ₁ ^ (k - 1) + d := by
  let u : Fin 3 → ℝ := ω ᵥ* Q
  let v : Fin 3 → ℝ := Q⁻¹ *ᵥ B
  refine ⟨u 1 * v 1 + u 2 * v 2, u 1 * v 2, u 0 * v 0, fun k ↦ ?_⟩
  have hpow : P ^ k = Q * (jordanForm2 μ₁) ^ k * Q⁻¹ := by rw [hP, conj_pow_eq hQ]
  calc
    kStepReward P B ω k = (ω ᵥ* (Q * (jordanForm2 μ₁) ^ k * Q⁻¹)) ⬝ᵥ B := by
        rw [kStepReward, hpow]
    _ = ((u ᵥ* (jordanForm2 μ₁) ^ k) ᵥ* Q⁻¹) ⬝ᵥ B := by simp only [u, Matrix.vecMul_vecMul]
    _ = (u ᵥ* (jordanForm2 μ₁) ^ k) ⬝ᵥ v := by rw [← Matrix.dotProduct_mulVec]
    _ = (u 1 * v 1 + u 2 * v 2) * μ₁ ^ k + u 1 * v 2 * (k : ℝ) * μ₁ ^ (k - 1) + u 0 * v 0 := by
        rw [jordanForm2_pow]
        simp only [dotProduct, Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_three]
        ring

/-- Convert a real linear combination `2 * (r * cos x - s * sin x)` into `a' * sin (x + b')`
with `a' ≥ 0` and `b' ∈ [0, 2π)`. -/
private lemma exists_amp_phase_sin (r s : ℝ) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ b' < 2 * Real.pi ∧
      ∀ x : ℝ, 2 * (r * Real.cos x - s * Real.sin x) = a' * Real.sin (x + b') := by
  let z : ℂ := ⟨-s, r⟩
  by_cases hz : z = 0
  · have hr : r = 0 := by simpa [z] using congrArg Complex.im hz
    have hs : s = 0 := neg_eq_zero.mp (by simpa [z] using congrArg Complex.re hz)
    exact ⟨0, 0, le_rfl, le_rfl, by positivity, fun x ↦ by simp [hr, hs]⟩
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let φ : ℝ := z.arg
    let b' : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
    have hb'0 : 0 ≤ b' := by
      dsimp only [b']; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hb'1 : b' < 2 * Real.pi := by
      dsimp only [b']; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · linarith
    have hcos : Real.cos b' = -s / ‖z‖ := by
      have harg : Real.cos φ = -s / ‖z‖ := by simpa [z, φ] using Complex.cos_arg hz
      dsimp only [b']; split_ifs <;> [exact harg; rw [Real.cos_add_two_pi, harg]]
    have hsin : Real.sin b' = r / ‖z‖ := by
      have harg : Real.sin φ = r / ‖z‖ := by simpa [z, φ] using Complex.sin_arg z
      dsimp only [b']; split_ifs <;> [exact harg; rw [Real.sin_add_two_pi, harg]]
    refine ⟨2 * ‖z‖, b', by positivity, hb'0, hb'1, fun x ↦ ?_⟩
    rw [Real.sin_add, hcos, hsin]; field_simp [hnorm_pos.ne']; ring

/-- Polar angle `θ ∈ (0, 2π)` for any non-real complex number `μ₁`. -/
private lemma exists_angle_of_im_ne_zero {μ₁ : ℂ} (hμ_im : μ₁.im ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧
      μ₁ = (‖μ₁‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hμ0 : μ₁ ≠ 0 := fun h ↦ hμ_im (by simp [h])
  let φ : ℝ := μ₁.arg
  by_cases him : 0 < μ₁.im
  · have hφ_nonneg : 0 ≤ φ := Complex.arg_nonneg_iff.mpr him.le
    have hφ_ne0 : φ ≠ 0 := fun h0 ↦ by
      have hsin := Complex.sin_arg μ₁
      rw [show μ₁.arg = 0 from h0, Real.sin_zero] at hsin
      have hpos : 0 < μ₁.im / ‖μ₁‖ := div_pos him (norm_pos_iff.mpr hμ0)
      linarith
    have hφ_lt_pi : φ < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hμ_im)
    exact ⟨φ, lt_of_le_of_ne hφ_nonneg (Ne.symm hφ_ne0),
      by linarith [Real.pi_pos], (Complex.norm_mul_exp_arg_mul_I μ₁).symm⟩
  · have him_neg : μ₁.im < 0 := lt_of_le_of_ne (not_lt.mp him) hμ_im
    have hφ_neg : φ < 0 := Complex.arg_neg_iff.mpr him_neg
    have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg μ₁
    refine ⟨φ + 2 * Real.pi, by linarith [Real.pi_pos], by linarith, ?_⟩
    have hexp : Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I]

/-- **Lemma 4, Case 3:** If `P.map (↑) = Q * jordanForm1 μ₁ (star μ₁) * Q⁻¹` over `ℂ` with
non-real `μ₁` (`μ₁.im ≠ 0`) and `‖μ₁‖ < 1`, then
`kStepReward P B ω k = a' * A ^ k * Real.sin (k * θ + b') + c'`
with `A ∈ (0, 1)`, `a' ≥ 0`, `θ ∈ (0, 2π)`, and `b' ∈ [0, 2π)` (e-companion `proof:lmaKR`). -/
theorem kStepReward_form_of_complex_conj {P : Matrix (Fin 3) (Fin 3) ℝ}
    {Q : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ : ℂ} (hQ : IsUnit Q)
    (hμ_im : μ₁.im ≠ 0) (hμ_norm : ‖μ₁‖ < 1)
    (hP : P.map ((↑) : ℝ → ℂ) = Q * jordanForm1 μ₁ (star μ₁) * Q⁻¹) (B ω : Fin 3 → ℝ) :
    ∃ a' A b' c' θ : ℝ,
      0 < A ∧ A < 1 ∧ 0 ≤ a' ∧ 0 < θ ∧ θ < 2 * Real.pi ∧ 0 ≤ b' ∧ b' < 2 * Real.pi ∧
      ∀ k : ℕ, kStepReward P B ω k = a' * A ^ k * Real.sin (k * θ + b') + c' := by
  let ωC : Fin 3 → ℂ := fun i ↦ (ω i : ℂ)
  let BC : Fin 3 → ℂ := fun i ↦ (B i : ℂ)
  let u : Fin 3 → ℂ := ωC ᵥ* Q
  let v : Fin 3 → ℂ := Q⁻¹ *ᵥ BC
  let c₀ : ℂ := u 0 * v 0
  let c₁ : ℂ := u 1 * v 1
  let c₂ : ℂ := u 2 * v 2
  have hval : ∀ k : ℕ, (kStepReward P B ω k : ℂ) =
      c₀ + c₁ * μ₁ ^ k + c₂ * (star μ₁) ^ k := fun k ↦ by
    have hpow_map : (P ^ k).map ((↑) : ℝ → ℂ) = (P.map ((↑) : ℝ → ℂ)) ^ k := by
      change (P ^ k).map Complex.ofRealHom = (P.map Complex.ofRealHom) ^ k
      exact Matrix.map_pow P Complex.ofRealHom k
    have hpow : (P ^ k).map ((↑) : ℝ → ℂ) =
        Q * jordanForm1 (μ₁ ^ k) ((star μ₁) ^ k) * Q⁻¹ := by
      rw [hpow_map, hP, conj_pow_eq hQ, jordanForm1_pow]
    have hcast : (kStepReward P B ω k : ℂ) = (ωC ᵥ* (P ^ k).map ((↑) : ℝ → ℂ)) ⬝ᵥ BC := by
      simp [kStepReward, ωC, BC, dotProduct, Matrix.vecMul]
    calc
      (kStepReward P B ω k : ℂ)
        = (ωC ᵥ* (Q * jordanForm1 (μ₁ ^ k) ((star μ₁) ^ k) * Q⁻¹)) ⬝ᵥ BC := by rw [hcast, hpow]
      _ = ((u ᵥ* jordanForm1 (μ₁ ^ k) ((star μ₁) ^ k)) ᵥ* Q⁻¹) ⬝ᵥ BC := by
            simp only [u, Matrix.vecMul_vecMul]
      _ = (u ᵥ* jordanForm1 (μ₁ ^ k) ((star μ₁) ^ k)) ⬝ᵥ v := by rw [← Matrix.dotProduct_mulVec]
      _ = c₀ + c₁ * μ₁ ^ k + c₂ * (star μ₁) ^ k := by
            simp only [c₀, c₁, c₂, dotProduct, Matrix.vecMul, jordanForm1, Matrix.of_apply,
              Fin.sum_univ_three]
            ring
  have hstar_lincomb : ∀ (a₀ a₁ a₂ μ : ℂ) (k : ℕ),
      star (a₀ + a₁ * μ ^ k + a₂ * (star μ) ^ k) =
        star a₀ + star a₂ * μ ^ k + star a₁ * (star μ) ^ k := fun a₀ a₁ a₂ μ k ↦ by
    simp only [star_add, star_mul, star_pow, star_star]; ring
  -- Reality of `kStepReward P B ω k` for `k = 0, 1, 2` forces `c₂ = star c₁`.
  have hdiff : ∀ k : ℕ,
      (c₀ - star c₀) + (c₁ - star c₂) * μ₁ ^ k + (c₂ - star c₁) * (star μ₁) ^ k = 0 := fun k ↦ by
    have hstar := congrArg star (hval k)
    rw [hstar_lincomb] at hstar
    have hreal : star ((kStepReward P B ω k : ℝ) : ℂ) = (kStepReward P B ω k : ℂ) := by simp
    rw [hreal] at hstar
    linear_combination hstar - hval k
  have hμ₂ne1 : star μ₁ ≠ 1 := fun h ↦ hμ_im (by
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im, Complex.one_im, neg_eq_zero] at him; exact him)
  have hμ₁neμ₂ : μ₁ ≠ star μ₁ := fun h ↦ hμ_im (by
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him; linarith)
  have hc₂ : c₂ = star c₁ := by
    have h0 := hdiff 0; have h1 := hdiff 1; have h2 := hdiff 2
    simp only [pow_zero, mul_one, pow_one] at h0 h1
    have hprod : (c₂ - star c₁) * (star μ₁ - 1) * (star μ₁ - μ₁) = 0 := by
      linear_combination h2 - (1 + μ₁) * h1 + μ₁ * h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (sub_ne_zero.mpr hμ₁neμ₂.symm))).resolve_right (sub_ne_zero.mpr hμ₂ne1))
  -- Polar decomposition of `μ₁` and amplitude-phase reduction.
  have hA_pos : 0 < ‖μ₁‖ := norm_pos_iff.mpr fun h ↦ hμ_im (by simp [h])
  obtain ⟨θ, hθ0, hθ1, hμ_polar⟩ := exists_angle_of_im_ne_zero hμ_im
  obtain ⟨a', b', ha', hb'0, hb'1, htrig⟩ := exists_amp_phase_sin c₁.re c₁.im
  refine ⟨a', ‖μ₁‖, b', c₀.re, θ, hA_pos, hμ_norm, ha', hθ0, hθ1, hb'0, hb'1, fun k ↦ ?_⟩
  have hre : kStepReward P B ω k = c₀.re + 2 * (c₁ * μ₁ ^ k).re := by
    have hk := congrArg Complex.re (hval k)
    rw [hc₂] at hk
    have hstar_mul : star c₁ * (star μ₁) ^ k = star (c₁ * μ₁ ^ k) := by
      symm; rw [star_mul, star_pow, mul_comm]
    rw [hstar_mul] at hk
    simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hk
    linarith
  have hpow_polar : μ₁ ^ k =
      ((‖μ₁‖ ^ k : ℝ) : ℂ) * (Real.cos (k * θ) + Real.sin (k * θ) * Complex.I) := by
    calc
      μ₁ ^ k = ((‖μ₁‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k :=
            congrArg (· ^ k) hμ_polar
      _ = (‖μ₁‖ : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) := by
            rw [mul_pow, ← Complex.exp_nat_mul]
      _ = ((‖μ₁‖ ^ k : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
            congr 1
            · push_cast; rfl
            · congr 1; push_cast; ring
      _ = ((‖μ₁‖ ^ k : ℝ) : ℂ) * (Real.cos (k * θ) + Real.sin (k * θ) * Complex.I) := by
            rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hmul_re : (c₁ * μ₁ ^ k).re =
      ‖μ₁‖ ^ k * (c₁.re * Real.cos (k * θ) - c₁.im * Real.sin (k * θ)) := by
    rw [hpow_polar]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      zero_mul, mul_one]
    ring
  rw [hre, hmul_re]
  have hsin := htrig (k * θ)
  linear_combination ‖μ₁‖ ^ k * hsin

/-- **Lemma 4 (`lemma:kStepForm`, Section 4.2):**
For any $3$-state primitive row-stochastic transition matrix `P`, initial belief
`ω ∈ StdSimplex ℝ (Fin 3)`, and reward vector `B : Fin 3 → ℝ`, the $k$-step expected active
reward $h(k) = \omega \mathbf{P}^k B'$ takes one of the three exact functional forms:
1. $h(k) = a_1 b_1^k + a_2 b_2^k + c$ with $|b_1|, |b_2| < 1$;
2. $h(k) = a b^k + c k b^{k-1} + d$ with $|b| < 1$;
3. $h(k) = a' A^k \sin(k \theta + b') + c'$ with $A \in (0, 1)$, $a' \ge 0$, $\theta \in (0, 2\pi)$,
   $b' \in [0, 2\pi)$. -/
theorem kStepReward_trichotomy (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive)
    (ω : StdSimplex ℝ (Fin 3)) (B : Fin 3 → ℝ) :
    (∃ a₁ b₁ a₂ b₂ c : ℝ, |b₁| < 1 ∧ |b₂| < 1 ∧
        ∀ k : ℕ, kStepReward P B (ω.weights : Fin 3 → ℝ) k = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c) ∨
      (∃ a b c d : ℝ, |b| < 1 ∧
        ∀ k : ℕ, kStepReward P B (ω.weights : Fin 3 → ℝ) k =
          a * b ^ k + c * (k : ℝ) * b ^ (k - 1) + d) ∨
      (∃ a' A b' c' θ : ℝ,
        0 < A ∧ A < 1 ∧ 0 ≤ a' ∧ 0 < θ ∧ θ < 2 * Real.pi ∧ 0 ≤ b' ∧ b' < 2 * Real.pi ∧
        ∀ k : ℕ, kStepReward P B (ω.weights : Fin 3 → ℝ) k =
          a' * A ^ k * Real.sin (k * θ + b') + c') := by
  rcases jordanForm_trichotomy P hP hprim with
    ⟨Q, μ₁, μ₂, hQ, hμ₁, hμ₂, hPQ⟩ |
    ⟨Q, μ, hQ, hμ, hPQ⟩ |
    ⟨Q, μ₁, hQ, hμ_im, hμ_norm, hPQ⟩
  · obtain ⟨a₁, a₂, c, hf⟩ := kStepReward_form_of_real_diag hQ hPQ B ω.weights
    exact Or.inl ⟨a₁, μ₁, a₂, μ₂, c, hμ₁, hμ₂, hf⟩
  · obtain ⟨a, c, d, hf⟩ := kStepReward_form_of_jordan2 hQ hPQ B ω.weights
    exact Or.inr (Or.inl ⟨a, μ, c, d, hμ, hf⟩)
  · exact Or.inr (Or.inr
      (kStepReward_form_of_complex_conj hQ hμ_im.ne' hμ_norm hPQ B ω.weights))

end KStepReward

end Papers.arxiv_2107_11939
