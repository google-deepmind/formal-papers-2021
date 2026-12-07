module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Discrete-Time Linear Time-Varying Perturbation Theory and Uniform Schur Bounds

This module formalizes discrete-time linear time-varying (LTV) state transition matrices,
discrete Duhamel (variation-of-constants) formulas, Kreisselmeier's LTV perturbation theorem,
uniform power bounds on compact families of Schur-stable matrices, and discrete-time $\ell_2$
exponential convolution bounds from Section III of Shahab and Miller (`arXiv:2109.10611v2`).

## Main declarations

- `Papers.arxiv_2109_10611.stateTransitionSteps`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix`: discrete-time
  state transition matrix $\boldsymbol{\Phi}_A(t, \tau)$ of a matrix sequence $A(t)$.
- `Papers.arxiv_2109_10611.stateTransitionMatrix_self`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_of_le`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_add_one`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_mul_stateTransitionMatrix`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_const`: base case, one-step forward recurrence,
  cocycle
  composition, and time-invariant power identity for $\boldsymbol{\Phi}_A(t, \tau)$.
- `Papers.arxiv_2109_10611.ltv_duhamel_solution`: discrete Duhamel variation-of-constants formula
  for
  $x(j + 1) = A(j) x(j) + \eta(j)$.
- `Papers.arxiv_2109_10611.stateTransitionSteps_add_eq`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_add_eq`:
  matrix perturbation Duhamel identity for $\boldsymbol{\Phi}_{A_0 + \Delta}(t, \tau)$.
- `Papers.arxiv_2109_10611.norm_stateTransitionMatrix_add_le_of_sum_bound`: Kreisselmeier's LTV
  perturbation theorem bounding $\|\boldsymbol{\Phi}_{A_0 + \Delta}(t, \tau)\| \le \bar{\gamma}
  \mu^{t - \tau}$ under sublinear cumulative perturbation bounds.
- `Papers.arxiv_2109_10611.exists_uniform_pow_bound_of_isCompact`: uniform exponential power bound
  $\|A^k\| \le \gamma \sigma^k$ over a compact set of Schur matrices with uniform spectral radius
  bound.
- `Papers.arxiv_2109_10611.sum_sq_le_of_exp_conv_bound`: discrete-time Young $\ell_2$ inequality
  for
  sequences bounded by an exponential decay term plus an exponential convolution.

## Source correspondence

- Section III, state transition matrix and Duhamel formulas:
  `Papers.arxiv_2109_10611.stateTransitionSteps`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix`,
  `Papers.arxiv_2109_10611.ltv_duhamel_solution`,
  `Papers.arxiv_2109_10611.stateTransitionSteps_add_eq`,
  `Papers.arxiv_2109_10611.stateTransitionMatrix_add_eq`.
- Proposition 4:
  `Papers.arxiv_2109_10611.norm_stateTransitionMatrix_add_le_of_sum_bound`.
- Compact uniform Schur power bound:
  `Papers.arxiv_2109_10611.exists_uniform_pow_bound_of_isCompact`.
- Discrete-time $\ell_2$ exponential convolution estimate (Section III / Appendix proofs):
  `Papers.arxiv_2109_10611.sum_sq_le_of_exp_conv_bound`.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2109_10611

/-! ### Part 1: Discrete-Time LTV State Transition Matrix and Duhamel Formulas -/

/-- Step-indexed state transition product $\prod_{j=0}^{k-1} A(\tau + j)$ ordered with later time
indices on the left: `stateTransitionSteps A τ 0 = 1` and
`stateTransitionSteps A τ (k + 1) = A (τ + k) * stateTransitionSteps A τ k`. -/
@[expose] def stateTransitionSteps {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 => A (τ + k) * stateTransitionSteps A τ k

/-- At zero steps, `stateTransitionSteps` is the identity matrix. -/
@[simp]
theorem stateTransitionSteps_zero {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) :
    stateTransitionSteps A τ 0 = 1 :=
  rfl

/-- One-step forward recursion for `stateTransitionSteps`. -/
@[simp]
theorem stateTransitionSteps_succ {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) (k : ℕ) :
    stateTransitionSteps A τ (k + 1) = A (τ + k) * stateTransitionSteps A τ k :=
  rfl

/-- Semigroup/cocycle composition law for `stateTransitionSteps`. -/
theorem stateTransitionSteps_add {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) (k m : ℕ) :
    stateTransitionSteps A (τ + k) m * stateTransitionSteps A τ k =
      stateTransitionSteps A τ (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      stateTransitionSteps A (τ + k) (m + 1) * stateTransitionSteps A τ k
        = A (τ + k + m) * (stateTransitionSteps A (τ + k) m * stateTransitionSteps A τ k) := by
          rw [stateTransitionSteps_succ, Matrix.mul_assoc]
      _ = A (τ + ↑(k + m)) * stateTransitionSteps A τ (k + m) := by
          rw [ih, Nat.cast_add, add_assoc]
      _ = stateTransitionSteps A τ (k + m + 1) := by
          rw [← stateTransitionSteps_succ, add_assoc]

/-- For a constant matrix sequence $A(t) \equiv A_0$, `stateTransitionSteps` reduces to the matrix
power $A_0^k$. -/
@[simp]
theorem stateTransitionSteps_const {N : ℕ} (A₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) (k : ℕ) :
    stateTransitionSteps (fun _ ↦ A₀) τ k = A₀ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateTransitionSteps_succ, ih, pow_succ']

/-- The discrete-time state transition matrix $\boldsymbol{\Phi}_A(t, \tau)$ of a time-varying
matrix sequence $A : \mathbb{Z} \to \mathbb{R}^{N \times N}$, equal to the identity matrix when
$t \le \tau$ and to $A(t - 1) A(t - 2) \cdots A(\tau)$ when $t > \tau$. -/
def stateTransitionMatrix {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (t τ : ℤ) :
    Matrix (Fin N) (Fin N) ℝ :=
  stateTransitionSteps A τ (t - τ).toNat

/-- At equal initial and final times, the state transition matrix is the identity. -/
@[simp]
theorem stateTransitionMatrix_self {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) :
    stateTransitionMatrix A τ τ = 1 := by
  simp [stateTransitionMatrix]

/-- Whenever $t \le \tau$, the state transition matrix $\boldsymbol{\Phi}_A(t, \tau)$ is the
identity matrix. -/
theorem stateTransitionMatrix_of_le {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) {t τ : ℤ}
    (h : t ≤ τ) : stateTransitionMatrix A t τ = 1 := by
  have h0 : (t - τ).toNat = 0 := Int.toNat_of_nonpos (sub_nonpos.mpr h)
  simp [stateTransitionMatrix, h0]

/-- Rewriting `stateTransitionMatrix` after $k \in \mathbb{N}$ forward steps in terms of
`stateTransitionSteps`. -/
theorem stateTransitionMatrix_add_nat {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) (k : ℕ) :
    stateTransitionMatrix A (τ + k) τ = stateTransitionSteps A τ k := by
  simp [stateTransitionMatrix]

/-- One-step forward recurrence
$\boldsymbol{\Phi}_A(t + 1, \tau) = A(t) \boldsymbol{\Phi}_A(t, \tau)$ for $\tau \le t$. -/
theorem stateTransitionMatrix_add_one {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) {t τ : ℤ}
    (h : τ ≤ t) :
    stateTransitionMatrix A (t + 1) τ = A t * stateTransitionMatrix A t τ := by
  have hk : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  have ht : τ + (t - τ).toNat = t := by omega
  rw [stateTransitionMatrix, hk, stateTransitionSteps_succ, ht, ← stateTransitionMatrix]

/-- Single-step state transition identity $\boldsymbol{\Phi}_A(t + 1, t) = A(t)$. -/
@[simp]
theorem stateTransitionMatrix_one_step {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ) (t : ℤ) :
    stateTransitionMatrix A (t + 1) t = A t := by
  rw [stateTransitionMatrix_add_one A (le_refl t), stateTransitionMatrix_self, Matrix.mul_one]

/-- Cocycle composition law $\boldsymbol{\Phi}_A(t, s) \boldsymbol{\Phi}_A(s, \tau) =
\boldsymbol{\Phi}_A(t, \tau)$ for $\tau \le s \le t$. -/
theorem stateTransitionMatrix_mul_stateTransitionMatrix {N : ℕ}
    (A : ℤ → Matrix (Fin N) (Fin N) ℝ) {τ s t : ℤ} (h₁ : τ ≤ s) (h₂ : s ≤ t) :
    stateTransitionMatrix A t s * stateTransitionMatrix A s τ = stateTransitionMatrix A t τ := by
  set k := (s - τ).toNat
  set m := (t - s).toNat
  have hs : s = τ + k := by omega
  have ht : t = τ + (k + m : ℕ) := by omega
  have hts : t = s + m := by omega
  calc
    stateTransitionMatrix A t s * stateTransitionMatrix A s τ
      = stateTransitionSteps A (τ + k) m * stateTransitionSteps A τ k := by
        rw [hts, stateTransitionMatrix_add_nat, hs, stateTransitionMatrix_add_nat]
    _ = stateTransitionSteps A τ (k + m) := stateTransitionSteps_add A τ k m
    _ = stateTransitionMatrix A t τ := by
        rw [ht, stateTransitionMatrix_add_nat]

/-- For a time-invariant matrix $A_0$, the state transition matrix is $A_0^{t - \tau}$. -/
theorem stateTransitionMatrix_const {N : ℕ} (A₀ : Matrix (Fin N) (Fin N) ℝ) {t τ : ℤ}
    (h : τ ≤ t) :
    stateTransitionMatrix (fun _ ↦ A₀) t τ = A₀ ^ (t - τ).toNat := by
  have ht : t = τ + (t - τ).toNat := by omega
  conv_lhs => rw [ht]
  rw [stateTransitionMatrix_add_nat, stateTransitionSteps_const]

/-- Composition of `Matrix.toEuclideanLin` with matrix multiplication. -/
theorem toEuclideanLin_mul_apply {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin P v) = Matrix.toEuclideanLin (M * P) v := by
  ext i
  exact congr_fun (Matrix.mulVec_mulVec v.ofLp M P) i

/-- Action of the identity matrix via `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) v = v := by
  ext i
  exact congr_fun (Matrix.one_mulVec v.ofLp) i

/-- Discrete Duhamel (variation-of-constants) formula for an LTV difference equation
$x(j + 1) = A(j) x(j) + \eta(j)$ over $j \in [\tau, t)$. -/
theorem ltv_duhamel_solution {N : ℕ} (A : ℤ → Matrix (Fin N) (Fin N) ℝ)
    (x η : ℤ → EuclideanSpace ℝ (Fin N)) {τ t : ℤ} (h : τ ≤ t)
    (hstep : ∀ j ∈ Finset.Ico τ t, x (j + 1) = Matrix.toEuclideanLin (A j) (x j) + η j) :
    x t = Matrix.toEuclideanLin (stateTransitionMatrix A t τ) (x τ) +
      ∑ j ∈ Finset.Ico τ t,
        Matrix.toEuclideanLin (stateTransitionMatrix A t (j + 1)) (η j) := by
  suffices hnat : ∀ k : ℕ, τ + k ≤ t →
      x (τ + k) = Matrix.toEuclideanLin (stateTransitionMatrix A (τ + k) τ) (x τ) +
        ∑ j ∈ Finset.Ico τ (τ + k),
          Matrix.toEuclideanLin (stateTransitionMatrix A (τ + k) (j + 1)) (η j) by
    have ht : t = τ + (t - τ).toNat := by omega
    have hres := hnat (t - τ).toNat (by omega)
    rwa [← ht] at hres
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hkt
    have hkt' : τ + k ≤ t := by omega
    have hmem : τ + (k : ℤ) ∈ Finset.Ico τ t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcast : τ + ((k + 1 : ℕ) : ℤ) = τ + k + 1 := by omega
    rw [hcast, hstep (τ + k) hmem, ih hkt', map_add, toEuclideanLin_mul_apply,
      ← stateTransitionMatrix_add_one A (by omega), map_sum]
    have hsum :
        ∑ x_1 ∈ Finset.Ico τ (τ + k),
          Matrix.toEuclideanLin (A (τ + k))
            (Matrix.toEuclideanLin (stateTransitionMatrix A (τ + k) (x_1 + 1)) (η x_1)) =
        ∑ x_1 ∈ Finset.Ico τ (τ + k),
          Matrix.toEuclideanLin (stateTransitionMatrix A (τ + k + 1) (x_1 + 1)) (η x_1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ τ + k := by
        have := (Finset.mem_Ico.mp hj).2
        omega
      rw [toEuclideanLin_mul_apply, ← stateTransitionMatrix_add_one A hj_le]
    rw [hsum, add_assoc]
    congr 1
    have hIco : Finset.Ico τ (τ + (k : ℤ) + 1) = insert (τ + (k : ℤ)) (Finset.Ico τ (τ + k)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : τ + (k : ℤ) ∉ Finset.Ico τ (τ + (k : ℤ)) := by simp
    rw [hIco, Finset.sum_insert hnotmem, stateTransitionMatrix_self, toEuclideanLin_one_apply,
      add_comm]

/-- Rewriting an integer `Finset.Ico` sum of length $k \in \mathbb{N}$ as a `Finset.range k` sum. -/
theorem int_sum_Ico_add_nat {α : Type*} [AddCommMonoid α] (f : ℤ → α) (τ : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.Ico τ (τ + k), f j = ∑ j ∈ Finset.range k, f (τ + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : τ + ((k + 1 : ℕ) : ℤ) = τ + (k : ℤ) + 1 := by omega
    have hIco : Finset.Ico τ (τ + (k : ℤ) + 1) = insert (τ + (k : ℤ)) (Finset.Ico τ (τ + k)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : τ + (k : ℤ) ∉ Finset.Ico τ (τ + (k : ℤ)) := by simp
    rw [hcast, hIco, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, add_comm]

/-- Step-indexed matrix perturbation Duhamel identity expanding
$\boldsymbol{\Phi}_{A_0 + \Delta}(\tau + k, \tau)$ around the unperturbed matrix power $A_0^k$. -/
theorem stateTransitionSteps_add_eq {N : ℕ} (A₀ : Matrix (Fin N) (Fin N) ℝ)
    (Δ : ℤ → Matrix (Fin N) (Fin N) ℝ) (τ : ℤ) (k : ℕ) :
    stateTransitionSteps (fun t ↦ A₀ + Δ t) τ k =
      A₀ ^ k + ∑ j ∈ Finset.range k,
        A₀ ^ (k - 1 - j) * Δ (τ + j) * stateTransitionSteps (fun t ↦ A₀ + Δ t) τ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stateTransitionSteps_succ, Matrix.add_mul]
    nth_rw 1 [ih]
    rw [Matrix.mul_add, ← pow_succ', Finset.mul_sum]
    have hsum :
        ∑ x ∈ Finset.range k,
          A₀ * (A₀ ^ (k - 1 - x) * Δ (τ + x) * stateTransitionSteps (fun t ↦ A₀ + Δ t) τ x) =
        ∑ x ∈ Finset.range k,
          A₀ ^ (k - x) * Δ (τ + x) * stateTransitionSteps (fun t ↦ A₀ + Δ t) τ x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - 1 - j + 1 = k - j := by omega
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ', hexp]
    rw [hsum, add_assoc]
    congr 1
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.one_mul]

/-- Time-indexed matrix perturbation Duhamel identity for
$\boldsymbol{\Phi}_{A_0 + \Delta}(t, \tau)$ when $\tau \le t$. -/
theorem stateTransitionMatrix_add_eq {N : ℕ} (A₀ : Matrix (Fin N) (Fin N) ℝ)
    (Δ : ℤ → Matrix (Fin N) (Fin N) ℝ) {τ t : ℤ} (h : τ ≤ t) :
    stateTransitionMatrix (fun s ↦ A₀ + Δ s) t τ =
      A₀ ^ (t - τ).toNat + ∑ j ∈ Finset.Ico τ t,
        A₀ ^ (t - 1 - j).toNat * Δ j * stateTransitionMatrix (fun s ↦ A₀ + Δ s) j τ := by
  set k := (t - τ).toNat
  have ht : t = τ + k := by omega
  rw [stateTransitionMatrix, stateTransitionSteps_add_eq]
  congr 1
  conv_rhs => rw [ht, int_sum_Ico_add_nat]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hexp : (τ + (k : ℤ) - 1 - (τ + (j : ℤ))).toNat = k - 1 - j := by omega
  rw [hexp, stateTransitionMatrix_add_nat]

/-! ### Part 2: Kreisselmeier's LTV Perturbation Theorem -/

/-- Discrete Volterra-Gronwall comparison sequence defined recursively by
$u_0 = \gamma$ and $u_{k+1} = (\sigma + \gamma d_k) u_k$. -/
private def gronwallSeq (γ σ : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ
  | k + 1 => (σ + γ * d k) * gronwallSeq γ σ d k

private theorem gronwallSeq_eq_mul_prod (γ σ : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    gronwallSeq γ σ d k = γ * ∏ j ∈ Finset.range k, (σ + γ * d j) := by
  induction k with
  | zero => simp [gronwallSeq]
  | succ k ih =>
    rw [gronwallSeq, ih, Finset.prod_range_succ]
    ring

private theorem gronwallSeq_eq_volterra (γ σ : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    gronwallSeq γ σ d k =
      γ * σ ^ k + ∑ j ∈ Finset.range k, γ * σ ^ (k - 1 - j) * d j * gronwallSeq γ σ d j := by
  induction k with
  | zero => simp [gronwallSeq]
  | succ k ih =>
    have hsplit :
        gronwallSeq γ σ d (k + 1) =
          σ * gronwallSeq γ σ d k + γ * d k * gronwallSeq γ σ d k := by
      simp only [gronwallSeq]
      ring
    rw [hsplit]
    nth_rw 1 [ih]
    rw [mul_add, Finset.mul_sum]
    have hpow : σ * (γ * σ ^ k) = γ * σ ^ (k + 1) := by
      rw [pow_succ']
      ring
    have hsum :
        ∑ x ∈ Finset.range k, σ * (γ * σ ^ (k - 1 - x) * d x * gronwallSeq γ σ d x) =
          ∑ x ∈ Finset.range k, γ * σ ^ (k - x) * d x * gronwallSeq γ σ d x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - 1 - j + 1 = k - j := by omega
      calc
        σ * (γ * σ ^ (k - 1 - j) * d j * gronwallSeq γ σ d j)
          = γ * (σ * σ ^ (k - 1 - j)) * d j * gronwallSeq γ σ d j := by ring
        _ = γ * σ ^ (k - 1 - j + 1) * d j * gronwallSeq γ σ d j := by rw [← pow_succ']
        _ = γ * σ ^ (k - j) * d j * gronwallSeq γ σ d j := by rw [hexp]
    rw [hpow, hsum, add_assoc]
    congr 1
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]

private theorem le_gronwallSeq_of_volterra_le {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    {d φ : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hφ : ∀ k, φ k ≤ γ * σ ^ k + ∑ j ∈ Finset.range k, γ * σ ^ (k - 1 - j) * d j * φ j) :
    ∀ k, φ k ≤ gronwallSeq γ σ d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    calc
      φ n ≤ γ * σ ^ n + ∑ j ∈ Finset.range n, γ * σ ^ (n - 1 - j) * d j * φ j := hφ n
      _ ≤ γ * σ ^ n +
            ∑ j ∈ Finset.range n, γ * σ ^ (n - 1 - j) * d j * gronwallSeq γ σ d j := by
          refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj ↦ ?_)
          have hcoef : 0 ≤ γ * σ ^ (n - 1 - j) * d j :=
            mul_nonneg (mul_nonneg hγ (pow_nonneg hσ _)) (hd j)
          exact mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.mp hj)) hcoef
      _ = gronwallSeq γ σ d n := (gronwallSeq_eq_volterra γ σ d n).symm

/-- Kreisselmeier's discrete-time LTV perturbation theorem: if $A_0 \in \mathcal{A}$ satisfies the
uniform exponential power bound $\|A_0^k\| \le \gamma \sigma^k$ with $\sigma \in (0, 1)$ and
$\gamma \ge 1$, then for every $\mu \in (\sigma, 1)$, $g_0, g_1 \ge 0$, and
$g_2 \in [0, (\mu - \sigma)/\gamma)$, there exists $\bar{\gamma} \ge 1$ such that whenever a
perturbation $\Delta(t)$ satisfies
$\sum_{j=\tau}^{t-1} \|\Delta(j)\| \le g_0 + g_1 \sqrt{t - \tau} + g_2 (t - \tau)$ on
$[t_{\mathrm{low}}, t_{\mathrm{high}}]$, the perturbed state transition matrix obeys
$\|\boldsymbol{\Phi}_{A_0 + \Delta}(t, \tau)\| \le \bar{\gamma} \mu^{t - \tau}$. -/
theorem norm_stateTransitionMatrix_add_le_of_sum_bound {N : ℕ}
    (𝒜 : Set (Matrix (Fin N) (Fin N) ℝ)) {σ γ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hγ : 1 ≤ γ)
    (hpow : ∀ A₀ ∈ 𝒜, ∀ k : ℕ,
      ‖(Matrix.toEuclideanLin (A₀ ^ k)).toContinuousLinearMap‖ ≤ γ * σ ^ k)
    {μ g₀ g₁ g₂ : ℝ} (hμ : μ ∈ Set.Ioo σ 1) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁)
    (hg₂ : g₂ ∈ Set.Ico 0 ((μ - σ) / γ)) :
    ∃ γBar : ℝ, 1 ≤ γBar ∧
      ∀ (tLow tHigh : ℤ) (A₀ : Matrix (Fin N) (Fin N) ℝ), A₀ ∈ 𝒜 →
        ∀ Δ : ℤ → Matrix (Fin N) (Fin N) ℝ,
          (∀ τ t : ℤ, tLow ≤ τ → τ < t → t ≤ tHigh →
            ∑ j ∈ Finset.Ico τ t, ‖(Matrix.toEuclideanLin (Δ j)).toContinuousLinearMap‖ ≤
              g₀ + g₁ * Real.sqrt ((t - τ : ℤ) : ℝ) + g₂ * ((t - τ : ℤ) : ℝ)) →
          ∀ τ t : ℤ, tLow ≤ τ → τ ≤ t → t ≤ tHigh →
            ‖(Matrix.toEuclideanLin
                (stateTransitionMatrix (fun s ↦ A₀ + Δ s) t τ)).toContinuousLinearMap‖ ≤
              γBar * μ ^ (t - τ).toNat := by
  have hγ_pos : 0 < γ := hσ₀.trans (lt_of_lt_of_le hσ₁ hγ)
  have hγ_nonneg : 0 ≤ γ := hγ_pos.le
  have hσ_nonneg : 0 ≤ σ := hσ₀.le
  have hg₂_nonneg : 0 ≤ g₂ := hg₂.1
  have hg₂_lt : γ * g₂ < μ - σ := by
    have := (lt_div_iff₀ hγ_pos).mp hg₂.2
    linarith
  set ρ : ℝ := (σ + γ * g₂ + μ) / 2
  set δ : ℝ := (μ - (σ + γ * g₂)) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hμ_pos : 0 < μ := hσ₀.trans hμ.1
  have hρ_pos : 0 < ρ :=
    div_pos
      (add_pos_of_nonneg_of_pos
        (add_nonneg hσ_nonneg (mul_nonneg hγ_nonneg hg₂_nonneg)) hμ_pos)
      zero_lt_two
  have hρ_le_μ : ρ ≤ μ := by
    dsimp [ρ]
    linarith
  set Cexp : ℝ := (γ * g₀ + (γ * g₁) ^ 2 / (4 * δ)) / ρ
  have hCexp_nonneg : 0 ≤ Cexp :=
    div_nonneg
      (add_nonneg (mul_nonneg hγ_nonneg hg₀)
        (div_nonneg (pow_nonneg (mul_nonneg hγ_nonneg hg₁) 2)
          (mul_nonneg (by norm_num) hδ_pos.le)))
      hρ_pos.le
  refine ⟨γ * Real.exp Cexp, ?_, ?_⟩
  · calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ γ * Real.exp Cexp :=
        mul_le_mul hγ (Real.one_le_exp hCexp_nonneg) zero_le_one hγ_nonneg
  · intro tLow tHigh A₀ hA₀ Δ hΔ τ t hτ_low hτt ht_high
    set k := (t - τ).toNat
    have ht_eq : t = τ + k := by omega
    change ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ k‖ ≤ (γ * Real.exp Cexp) * μ ^ k
    let d : ℕ → ℝ := fun j ↦ ‖Δ (τ + j)‖
    let φ : ℕ → ℝ := fun m ↦ ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ m‖
    have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦ norm_nonneg _
    have hφ_volterra : ∀ m,
        φ m ≤ γ * σ ^ m + ∑ j ∈ Finset.range m, γ * σ ^ (m - 1 - j) * d j * φ j := by
      intro m
      dsimp [φ]
      rw [stateTransitionSteps_add_eq]
      calc
        ‖A₀ ^ m + ∑ j ∈ Finset.range m,
            A₀ ^ (m - 1 - j) * Δ (τ + j) * stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖
          ≤ ‖A₀ ^ m‖ + ‖∑ j ∈ Finset.range m,
              A₀ ^ (m - 1 - j) * Δ (τ + j) * stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖ :=
            norm_add_le _ _
        _ ≤ γ * σ ^ m + ∑ j ∈ Finset.range m,
              ‖A₀ ^ (m - 1 - j) * Δ (τ + j) * stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖ :=
            add_le_add (hpow A₀ hA₀ m) (norm_sum_le _ _)
        _ ≤ γ * σ ^ m + ∑ j ∈ Finset.range m,
              (γ * σ ^ (m - 1 - j) * d j * ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖) := by
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun j _ ↦ ?_)
            calc
              ‖A₀ ^ (m - 1 - j) * Δ (τ + j) * stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖
                ≤ ‖A₀ ^ (m - 1 - j) * Δ (τ + j)‖ *
                    ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖ := norm_mul_le _ _
              _ ≤ (‖A₀ ^ (m - 1 - j)‖ * ‖Δ (τ + j)‖) *
                    ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (γ * σ ^ (m - 1 - j) * d j) *
                    ‖stateTransitionSteps (fun s ↦ A₀ + Δ s) τ j‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hpow A₀ hA₀ (m - 1 - j)) (norm_nonneg _))
                    (norm_nonneg _)
    have hφ_le_prod : φ k ≤ γ * ∏ j ∈ Finset.range k, (σ + γ * d j) := by
      rw [← gronwallSeq_eq_mul_prod]
      exact le_gronwallSeq_of_volterra_le hγ_nonneg hσ_nonneg hd_nonneg hφ_volterra k
    rcases Nat.eq_zero_or_pos k with hk_zero | hk_pos
    · change φ k ≤ (γ * Real.exp Cexp) * μ ^ k
      rw [hk_zero] at hφ_le_prod ⊢
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero] at hφ_le_prod ⊢
      exact hφ_le_prod.trans (le_mul_of_one_le_right hγ_nonneg (Real.one_le_exp hCexp_nonneg))
    · have hprod_exp :
          ∏ j ∈ Finset.range k, (σ + γ * d j) ≤
            ρ ^ k * Real.exp (((σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j) / ρ) := by
        have hterm : ∀ j : ℕ,
            σ + γ * d j ≤ ρ * Real.exp ((σ - ρ + γ * d j) / ρ) := by
          intro j
          have hEq : σ + γ * d j = ρ * ((σ - ρ + γ * d j) / ρ + 1) := by
            have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
            field_simp
            ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hρ_pos.le
        have hprod_le : ∀ m : ℕ,
            ∏ j ∈ Finset.range m, (σ + γ * d j) ≤
              ∏ j ∈ Finset.range m, (ρ * Real.exp ((σ - ρ + γ * d j) / ρ)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            exact mul_le_mul ih (hterm m)
              (add_nonneg hσ_nonneg (mul_nonneg hγ_nonneg (hd_nonneg m)))
              (Finset.prod_nonneg fun j _ ↦ mul_nonneg hρ_pos.le (Real.exp_nonneg _))
        calc
          ∏ j ∈ Finset.range k, (σ + γ * d j)
            ≤ ∏ j ∈ Finset.range k, (ρ * Real.exp ((σ - ρ + γ * d j) / ρ)) := hprod_le k
          _ = (∏ _j ∈ Finset.range k, ρ) *
                ∏ j ∈ Finset.range k, Real.exp ((σ - ρ + γ * d j) / ρ) :=
              Finset.prod_mul_distrib
          _ = ρ ^ k * Real.exp (∑ j ∈ Finset.range k, (σ - ρ + γ * d j) / ρ) := by
              rw [Finset.prod_const, Finset.card_range, ← Real.exp_sum]
          _ = ρ ^ k * Real.exp (((σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j) / ρ) := by
              congr 2
              rw [← Finset.sum_div]
              congr 1
              calc
                ∑ j ∈ Finset.range k, (σ - ρ + γ * d j)
                  = (∑ _j ∈ Finset.range k, (σ - ρ)) + ∑ j ∈ Finset.range k, γ * d j :=
                    Finset.sum_add_distrib
                _ = (σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (k : ℝ),
                      ← Finset.mul_sum]
      have hτ_lt_t : τ < t := by omega
      have hsum_d :
          ∑ j ∈ Finset.range k, d j ≤ g₀ + g₁ * Real.sqrt (k : ℝ) + g₂ * (k : ℝ) := by
        have hIco : ∑ j ∈ Finset.range k, d j = ∑ j ∈ Finset.Ico τ t, ‖Δ j‖ := by
          rw [ht_eq, int_sum_Ico_add_nat]
        have hsub : ((t - τ : ℤ) : ℝ) = (k : ℝ) := by
          have : t - τ = (k : ℤ) := by omega
          exact_mod_cast this
        rw [hIco, ← hsub]
        exact hΔ τ t hτ_low hτ_lt_t ht_high
      have hquad :
          (σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j ≤
            γ * g₀ + (γ * g₁) ^ 2 / (4 * δ) := by
        have h1 :
            (σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j ≤
              (σ - ρ) * (k : ℝ) + γ * (g₀ + g₁ * Real.sqrt (k : ℝ) + g₂ * (k : ℝ)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsum_d hγ_nonneg)
        have h2 :
            (σ - ρ) * (k : ℝ) + γ * (g₀ + g₁ * Real.sqrt (k : ℝ) + g₂ * (k : ℝ)) =
              γ * g₀ + (γ * g₁ * Real.sqrt (k : ℝ) - δ * (k : ℝ)) := by
          dsimp [ρ, δ]
          ring
        have h3 :
            γ * g₁ * Real.sqrt (k : ℝ) - δ * (k : ℝ) =
              (γ * g₁) ^ 2 / (4 * δ) - δ * (Real.sqrt (k : ℝ) - γ * g₁ / (2 * δ)) ^ 2 := by
          have hsqrt : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
          have hδ_ne : δ ≠ 0 := hδ_pos.ne'
          calc
            γ * g₁ * Real.sqrt (k : ℝ) - δ * (k : ℝ)
              = γ * g₁ * Real.sqrt (k : ℝ) - δ * Real.sqrt (k : ℝ) ^ 2 := by rw [hsqrt]
            _ = (γ * g₁) ^ 2 / (4 * δ) - δ * (Real.sqrt (k : ℝ) - γ * g₁ / (2 * δ)) ^ 2 := by
              field_simp
              ring
        have h4 : 0 ≤ δ * (Real.sqrt (k : ℝ) - γ * g₁ / (2 * δ)) ^ 2 :=
          mul_nonneg hδ_pos.le (sq_nonneg _)
        linarith
      have hexp_le :
          Real.exp (((σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j) / ρ) ≤ Real.exp Cexp := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right hquad hρ_pos.le
      calc
        φ k ≤ γ * (ρ ^ k * Real.exp (((σ - ρ) * (k : ℝ) + γ * ∑ j ∈ Finset.range k, d j) / ρ)) :=
          hφ_le_prod.trans (mul_le_mul_of_nonneg_left hprod_exp hγ_nonneg)
        _ ≤ γ * (μ ^ k * Real.exp Cexp) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ_nonneg
          exact mul_le_mul (pow_le_pow_left₀ hρ_pos.le hρ_le_μ k) hexp_le
            (Real.exp_nonneg _) (pow_nonneg (hρ_pos.le.trans hρ_le_μ) k)
        _ = (γ * Real.exp Cexp) * μ ^ k := by ring

/-! ### Part 3: Uniform Power Bound on Compact Sets of Schur Matrices -/

private theorem l2_opNorm_one_le {N : ℕ} : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
  change ‖(Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ)).toContinuousLinearMap‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) v‖ ≤ 1 * ‖v‖
  rw [toEuclideanLin_one_apply, one_mul]

private theorem l2_opNorm_pow_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero =>
    simpa using l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (norm_mul_le M (M ^ k)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg M))

private theorem map_ofRealHom_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (c • A).map Complex.ofRealHom = (c : ℂ) • A.map Complex.ofRealHom := by
  ext i j
  simp

private theorem isSchurStable_inv_smul_of_spectrum_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {lamMin σ : ℝ} (hlam : 0 ≤ lamMin) (hσ : lamMin < σ)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ lamMin) :
    (σ⁻¹ • A).IsSchurStable := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt hlam hσ
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro ν hν
  let u : ℂˣ := Units.mk0 (σ : ℂ) (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have huA : u • ((σ⁻¹ • A).map Complex.ofRealHom) = A.map Complex.ofRealHom := by
    rw [map_ofRealHom_smul]
    ext i j
    simp only [u, Units.smul_def, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      smul_eq_mul, Units.val_mk0, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
  have huν : (σ : ℂ) * ν ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    have hmem : u • ν ∈ spectrum ℂ (u • ((σ⁻¹ • A).map Complex.ofRealHom)) :=
      (spectrum.smul_mem_smul_iff (r := u)).mpr hν
    rwa [huA, Units.smul_def] at hmem
  have hbound : ‖(σ : ℂ) * ν‖ ≤ lamMin := hspec ((σ : ℂ) * ν) huν
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at hbound
  have hlt : σ * ‖ν‖ < σ * 1 := by linarith
  exact lt_of_mul_lt_mul_left hlt hσ_pos.le

private theorem exists_pow_norm_lt_of_spectrum_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {lamMin σ : ℝ} (hlam : 0 ≤ lamMin) (hσ : lamMin < σ)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ lamMin) :
    ∃ K : ℕ, 1 ≤ K ∧ ‖A ^ K‖ < σ ^ K := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt hlam hσ
  have hSchur : (σ⁻¹ • A).IsSchurStable :=
    isSchurStable_inv_smul_of_spectrum_le A hlam hσ hspec
  have hTendsto : Tendsto (fun k : ℕ ↦ ‖(σ⁻¹ • A) ^ k‖) atTop (nhds 0) := by
    have hcomp := (continuous_norm.tendsto (0 : Matrix (Fin N) (Fin N) ℝ)).comp hSchur
    rw [norm_zero] at hcomp
    exact hcomp
  have hEv : ∀ᶠ k : ℕ in atTop, ‖(σ⁻¹ • A) ^ k‖ < 1 :=
    hTendsto.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨K₀, hK₀⟩
  refine ⟨max 1 K₀, le_max_left 1 K₀, ?_⟩
  set K := max 1 K₀
  have hlt : ‖(σ⁻¹ • A) ^ K‖ < 1 := hK₀ K (le_max_right 1 K₀)
  rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hσ_pos.le) K),
    inv_pow] at hlt
  have hσK_pos : 0 < σ ^ K := pow_pos hσ_pos K
  calc
    ‖A ^ K‖ = σ ^ K * ((σ ^ K)⁻¹ * ‖A ^ K‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hσK_pos.ne', one_mul]
    _ < σ ^ K * 1 := mul_lt_mul_of_pos_left hlt hσK_pos
    _ = σ ^ K := mul_one _

/-- Uniform exponential power bound on a compact family of Schur matrices: if
$\mathcal{A} \subset \mathbb{R}^{N \times N}$ is compact and every eigenvalue of every
$A \in \mathcal{A}$ has modulus at most $\underline{\lambda} \in [0, 1)$, then for every
$\sigma \in (\underline{\lambda}, 1)$ there exists $\gamma \ge 1$ such that
$\|A^k\| \le \gamma \sigma^k$ for all $A \in \mathcal{A}$ and all $k \in \mathbb{N}$. -/
theorem exists_uniform_pow_bound_of_isCompact {N : ℕ}
    {𝒜 : Set (Matrix (Fin N) (Fin N) ℝ)} (h𝒜 : IsCompact 𝒜)
    {lamMin : ℝ} (hlam : lamMin ∈ Set.Ico (0 : ℝ) 1)
    (hspec : ∀ A ∈ 𝒜, ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ lamMin)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo lamMin 1) :
    ∃ γ : ℝ, 1 ≤ γ ∧
      ∀ A ∈ 𝒜, ∀ k : ℕ, ‖(Matrix.toEuclideanLin (A ^ k)).toContinuousLinearMap‖ ≤ γ * σ ^ k := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt hlam.1 hσ.1
  have hK_exists : ∀ x : 𝒜, ∃ K : ℕ, 1 ≤ K ∧ ‖x.1 ^ K‖ < σ ^ K := fun x ↦
    exists_pow_norm_lt_of_spectrum_le x.1 hlam.1 hσ.1 (hspec x.1 x.2)
  choose K hK_ge hK_lt using hK_exists
  let U : 𝒜 → Set (Matrix (Fin N) (Fin N) ℝ) := fun x ↦
    {M | ‖M ^ K x‖ < σ ^ K x ∧ ‖M‖ < ‖x.1‖ + 1}
  have hU_open : ∀ x : 𝒜, IsOpen (U x) := fun x ↦
    IsOpen.inter
      (isOpen_lt (continuous_norm.comp (continuous_pow (K x))) continuous_const)
      (isOpen_lt continuous_norm continuous_const)
  have hU_cov : 𝒜 ⊆ ⋃ x : 𝒜, U x := by
    intro A hA
    refine Set.mem_iUnion.mpr ⟨⟨A, hA⟩, ?_⟩
    exact ⟨hK_lt ⟨A, hA⟩, lt_add_one ‖A‖⟩
  obtain ⟨t, ht_cov⟩ := h𝒜.elim_finite_subcover U hU_open hU_cov
  let C : 𝒜 → ℝ := fun x ↦ ((‖x.1‖ + 1) / σ) ^ K x
  have hC_ge_one : ∀ x : 𝒜, 1 ≤ C x := by
    intro x
    have hbase : 1 ≤ (‖x.1‖ + 1) / σ := by
      rw [one_le_div hσ_pos]
      have : 0 ≤ ‖x.1‖ := norm_nonneg _
      linarith [hσ.2]
    exact one_le_pow₀ hbase
  have hC_nonneg : ∀ x : 𝒜, 0 ≤ C x := fun x ↦ zero_le_one.trans (hC_ge_one x)
  refine ⟨1 + ∑ x ∈ t, C x, ?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x _ ↦ hC_nonneg x
    linarith
  · intro A hA k
    change ‖A ^ k‖ ≤ (1 + ∑ x ∈ t, C x) * σ ^ k
    have hA_mem := ht_cov hA
    simp only [Set.mem_iUnion] at hA_mem
    rcases hA_mem with ⟨x, hx_t, hx_U⟩
    have hAK : ‖A ^ K x‖ ≤ σ ^ K x := hx_U.1.le
    have hA1 : ‖A‖ ≤ ‖x.1‖ + 1 := hx_U.2.le
    have hK_pos : 0 < K x := lt_of_lt_of_le zero_lt_one (hK_ge x)
    set q := k / K x
    set r := k % K x
    have hk_div : k = K x * q + r := (Nat.div_add_mod k (K x)).symm
    have hr_le : r ≤ K x := (Nat.mod_lt k hK_pos).le
    have hbase_ge_one : 1 ≤ (‖x.1‖ + 1) / σ := by
      rw [one_le_div hσ_pos]
      have : 0 ≤ ‖x.1‖ := norm_nonneg _
      linarith [hσ.2]
    have hA_le_mul : ‖A‖ ≤ ((‖x.1‖ + 1) / σ) * σ := by
      rw [div_mul_cancel₀ _ hσ_pos.ne']
      exact hA1
    have hCx_le : C x ≤ 1 + ∑ y ∈ t, C y := by
      have hsingle : C x ≤ ∑ y ∈ t, C y := Finset.single_le_sum (fun y _ ↦ hC_nonneg y) hx_t
      linarith
    calc
      ‖A ^ k‖ = ‖(A ^ K x) ^ q * A ^ r‖ := by
        rw [hk_div, pow_add, pow_mul]
      _ ≤ ‖(A ^ K x) ^ q‖ * ‖A ^ r‖ := norm_mul_le _ _
      _ ≤ ‖A ^ K x‖ ^ q * ‖A‖ ^ r :=
        mul_le_mul (l2_opNorm_pow_le (A ^ K x) q) (l2_opNorm_pow_le A r)
          (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ (σ ^ K x) ^ q * (((‖x.1‖ + 1) / σ) * σ) ^ r :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hAK q)
          (pow_le_pow_left₀ (norm_nonneg _) hA_le_mul r)
          (pow_nonneg (norm_nonneg _) r)
          (pow_nonneg (pow_nonneg hσ_pos.le _) q)
      _ = ((‖x.1‖ + 1) / σ) ^ r * σ ^ k := by
        rw [mul_pow, ← pow_mul, mul_left_comm (σ ^ (K x * q)), ← pow_add, ← hk_div]
      _ ≤ C x * σ ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase_ge_one hr_le) (pow_nonneg hσ_pos.le k)
      _ ≤ (1 + ∑ y ∈ t, C y) * σ ^ k :=
        mul_le_mul_of_nonneg_right hCx_le (pow_nonneg hσ_pos.le k)

/-! ### Part 4: Discrete-Time Young $\ell_2$ Exponential Convolution Bound -/

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr₁
  have hident : (∑ i ∈ Finset.range N, r ^ i) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [le_div_iff₀ hsub_pos, hident]
  have : 0 ≤ r ^ N := pow_nonneg hr₀ N
  linarith

private theorem reflected_geom_sum_le_inv_one_sub {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), r ^ (k - j) ≤ 1 / (1 - r) := by
  have hrefl : ∑ j ∈ Finset.range (k + 1), r ^ (k - j) = ∑ i ∈ Finset.range (k + 1), r ^ i := by
    simpa [Nat.succ_sub_succ_eq_sub] using (Finset.sum_range_reflect (fun i ↦ r ^ i) (k + 1))
  rw [hrefl]
  exact geom_sum_le_inv_one_sub hr₀ hr₁ (k + 1)

private theorem sq_sum_exp_conv_le {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (b : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * b j) ^ 2 ≤
      (1 / (1 - σ)) * ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 := by
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun j ↦ Real.sqrt (σ ^ (k - j)))
      (fun j ↦ Real.sqrt (σ ^ (k - j)) * b j)
  have h1 :
      ∑ j ∈ Finset.range (k + 1),
        Real.sqrt (σ ^ (k - j)) * (Real.sqrt (σ ^ (k - j)) * b j) =
      ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * b j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hσ₀ _)]
  have h2 :
      ∑ j ∈ Finset.range (k + 1), Real.sqrt (σ ^ (k - j)) ^ 2 =
      ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.sq_sqrt (pow_nonneg hσ₀ _)
  have h3 :
      ∑ j ∈ Finset.range (k + 1), (Real.sqrt (σ ^ (k - j)) * b j) ^ 2 =
      ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hσ₀ _)]
  rw [h1, h2, h3] at hcs
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hσ₀ _) (sq_nonneg _)
  exact hcs.trans
    (mul_le_mul_of_nonneg_right (reflected_geom_sum_le_inv_one_sub hσ₀ hσ₁ k) hsum_nonneg)

private theorem double_sum_exp_conv_eq (σ : ℝ) (w : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * w j =
      ∑ j ∈ Finset.range M, w j * ∑ i ∈ Finset.range (M - j), σ ^ i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    conv_lhs =>
      rhs
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, Nat.add_sub_self_left, Finset.sum_range_one,
      pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hsub : M + 1 - j = (M - j) + 1 := by omega
    rw [hsub, Finset.sum_range_succ, mul_add, mul_comm (w j) (σ ^ (M - j))]

/-- Discrete-time $\ell_2$ exponential convolution bound: if $\sigma \in (0, 1)$, $C_0, C_1 \ge 0$,
and nonnegative sequences $a, b : \mathbb{N} \to \mathbb{R}$ satisfy
$a_k \le C_0 \sigma^k + C_1 \sum_{j=0}^k \sigma^{k-j} b_j$ for all $k \in \mathbb{N}$, then for
every horizon $M \in \mathbb{N}$,
$\sum_{k=0}^{M-1} a_k^2 \le \frac{2 C_0^2}{1 - \sigma^2} + \frac{2 C_1^2}{(1 - \sigma)^2}
\sum_{j=0}^{M-1} b_j^2$. -/
theorem sum_sq_le_of_exp_conv_bound {σ C₀ C₁ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k)
    (hconv : ∀ k : ℕ, a k ≤ C₀ * σ ^ k + C₁ * ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * b j)
    (M : ℕ) :
    ∑ k ∈ Finset.range M, (a k) ^ 2 ≤
      2 * C₀ ^ 2 / (1 - σ ^ 2) +
        2 * C₁ ^ 2 / (1 - σ) ^ 2 * ∑ j ∈ Finset.range M, (b j) ^ 2 := by
  have hσ₀ : 0 ≤ σ := hσ.1.le
  have hσ₁ : σ < 1 := hσ.2
  have h1sub_pos : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hσ2_lt : σ ^ 2 < 1 := by nlinarith [hσ.1, hσ.2]
  have hC₀_sq : 0 ≤ C₀ ^ 2 := pow_nonneg hC₀ 2
  have hC₁_sq : 0 ≤ C₁ ^ 2 := pow_nonneg hC₁ 2
  have hterm : ∀ k : ℕ,
      (a k) ^ 2 ≤
        2 * C₀ ^ 2 * (σ ^ 2) ^ k +
          (2 * C₁ ^ 2 * (1 / (1 - σ))) *
            ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 := by
    intro k
    set S := ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * b j
    have h_ak_sq : (a k) ^ 2 ≤ (C₀ * σ ^ k + C₁ * S) ^ 2 :=
      pow_le_pow_left₀ (ha k) (hconv k) 2
    have h_two_sq :
        (C₀ * σ ^ k + C₁ * S) ^ 2 ≤ 2 * (C₀ * σ ^ k) ^ 2 + 2 * (C₁ * S) ^ 2 := by
      have : 0 ≤ (C₀ * σ ^ k - C₁ * S) ^ 2 := sq_nonneg _
      linarith
    have hpow_swap : (C₀ * σ ^ k) ^ 2 = C₀ ^ 2 * (σ ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    have hS_sq :
        (C₁ * S) ^ 2 ≤
          C₁ ^ 2 * ((1 / (1 - σ)) * ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_sum_exp_conv_le hσ₀ hσ₁ b k) hC₁_sq
    calc
      (a k) ^ 2 ≤ 2 * (C₀ * σ ^ k) ^ 2 + 2 * (C₁ * S) ^ 2 := h_ak_sq.trans h_two_sq
      _ ≤ 2 * (C₀ ^ 2 * (σ ^ 2) ^ k) +
            2 * (C₁ ^ 2 * ((1 / (1 - σ)) *
              ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2)) := by
          rw [hpow_swap]
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hS_sq zero_le_two)
      _ = 2 * C₀ ^ 2 * (σ ^ 2) ^ k +
            (2 * C₁ ^ 2 * (1 / (1 - σ))) *
              ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 := by
          ring
  have hsum_first :
      2 * C₀ ^ 2 * ∑ k ∈ Finset.range M, (σ ^ 2) ^ k ≤ 2 * C₀ ^ 2 / (1 - σ ^ 2) := by
    calc
      2 * C₀ ^ 2 * ∑ k ∈ Finset.range M, (σ ^ 2) ^ k
        ≤ 2 * C₀ ^ 2 * (1 / (1 - σ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (geom_sum_le_inv_one_sub (sq_nonneg σ) hσ2_lt M) (mul_nonneg zero_le_two hC₀_sq)
      _ = 2 * C₀ ^ 2 / (1 - σ ^ 2) := by ring
  have hsum_second :
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 ≤
        (1 / (1 - σ)) * ∑ j ∈ Finset.range M, (b j) ^ 2 := by
    rw [double_sum_exp_conv_eq σ (fun j ↦ (b j) ^ 2) M, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      (b j) ^ 2 * ∑ i ∈ Finset.range (M - j), σ ^ i
        ≤ (b j) ^ 2 * (1 / (1 - σ)) :=
          mul_le_mul_of_nonneg_left
            (geom_sum_le_inv_one_sub hσ₀ hσ₁ (M - j)) (pow_nonneg (hb j) 2)
      _ = (1 / (1 - σ)) * (b j) ^ 2 := mul_comm _ _
  calc
    ∑ k ∈ Finset.range M, (a k) ^ 2
      ≤ ∑ k ∈ Finset.range M,
          (2 * C₀ ^ 2 * (σ ^ 2) ^ k +
            (2 * C₁ ^ 2 * (1 / (1 - σ))) *
              ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * C₀ ^ 2 * (∑ k ∈ Finset.range M, (σ ^ 2) ^ k) +
          (2 * C₁ ^ 2 * (1 / (1 - σ))) *
            ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), σ ^ (k - j) * (b j) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * C₀ ^ 2 / (1 - σ ^ 2) +
          (2 * C₁ ^ 2 * (1 / (1 - σ))) * ((1 / (1 - σ)) * ∑ j ∈ Finset.range M, (b j) ^ 2) := by
        refine add_le_add hsum_first ?_
        exact mul_le_mul_of_nonneg_left hsum_second (by positivity)
    _ = 2 * C₀ ^ 2 / (1 - σ ^ 2) +
          2 * C₁ ^ 2 / (1 - σ) ^ 2 * ∑ j ∈ Finset.range M, (b j) ^ 2 := by
        have h1sub_ne : 1 - σ ≠ 0 := h1sub_pos.ne'
        congr 1
        field_simp

end Papers.arxiv_2109_10611
