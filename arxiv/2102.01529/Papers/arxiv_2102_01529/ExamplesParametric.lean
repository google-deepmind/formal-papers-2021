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

public import «Papers».arxiv_2102_01529.PositiveConditionals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parametric Pure State, Conditional Domains, and Inference Outside the Domain

This module formalizes the parametric two-qubit worked examples from Sections 4 and 5 of Arthur J.
Parzygnat, *Conditional Distributions for Quantum Systems* (`arXiv:2102.01529v3`):

* **Example 4.13** (`ex:noconditional`, Eqs. 4.14–4.18): parametric pure state $|\Psi(p)\rangle$
  for $p \in (0, 1)$, its density matrix $\nu(p)$ and invertible marginals $\rho(p), \sigma(p)$,
  categorical uniqueness (`ex4_13_conditional_isUnique` via `matrix_conditional_unique`), explicit
  $2 \times 2$ formulas for $F, G^*, G, F^*$, failure of $*$-preservation and positivity when
  $p \ne \frac{1}{2}$, and positivity via transposed unitary conjugation when $p = \frac{1}{2}$.
* **Example 5.10** (`ex:conditionaldomains`, Eqs. 5.11–5.12): explicit characterization of the
  commutant $*$-subalgebras $\mathcal{A}_{\rho(p)^c}, \mathcal{B}_{\sigma(p)^c}$ and conditional
  domain operator systems $\mathcal{B}_{\nu(p)}, \mathcal{A}_{\nu(p)}$ for $p \ne \frac{1}{2}$.
* **Example 5.14** (`ex:Bobinfersoutsideconditionaldomain`): Hadamard basis states $|\pm\rangle$,
  wave-collapse decomposition $|\Psi\rangle = \sqrt{p}|-\uparrow\rangle +
  \sqrt{q}|+\downarrow\rangle$,
  inference inside $\mathcal{A}_{\rho^c}$ on $|-\rangle\langle -|$ versus outside
  $\mathcal{A}_{\rho^c}$ on $|\uparrow\rangle\langle\uparrow|$ (yielding a non-orthogonal
  idempotent projection onto $\mathrm{span}\{\sqrt{p}|\uparrow\rangle +
  \sqrt{q}|\downarrow\rangle\}$
  for $p \ne \frac{1}{2}$, which becomes orthogonal $|+\rangle\langle +|$ at $p = \frac{1}{2}$),
  and comparison with Leifer–Spekkens acausal belief propagation (`acausalBeliefPropLin`).
-/

public section

namespace Papers.arxiv_2102_01529

open scoped ComplexOrder Kronecker Matrix MatrixOrder

/-! ### Private Matrix and Square-Root Helpers -/

private lemma pmat2_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) ℂ} (h1 : A * B = 1) :
    IsUnit A.det ∧ A⁻¹ = B := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one B.det hdet
  have hinv : A⁻¹ = B := by
    calc
      A⁻¹ = A⁻¹ * (A * B) := by rw [h1, mul_one]
      _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul _ hu, one_mul]
  exact ⟨hu, hinv⟩

private lemma sqrt_mul_div_left {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt (p * q) : ℂ) / (q : ℂ) = (Real.sqrt (p / q) : ℂ) := by
  have hr : Real.sqrt (p * q) / q = Real.sqrt (p / q) := by
    calc
      Real.sqrt (p * q) / q = Real.sqrt (p * q) / Real.sqrt (q ^ 2) := by
        rw [Real.sqrt_sq hq.le]
      _ = Real.sqrt ((p * q) / q ^ 2) := (Real.sqrt_div (mul_nonneg hp.le hq.le) (q ^ 2)).symm
      _ = Real.sqrt (p / q) := by
        congr 1
        field_simp [hq.ne']
  exact_mod_cast hr

private lemma sqrt_mul_div_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt (p * q) : ℂ) / (p : ℂ) = (Real.sqrt (q / p) : ℂ) := by
  rw [mul_comm p q]
  exact sqrt_mul_div_left hq hp

private lemma sqrt_half_mul_sqrt_half {a b : ℝ} (ha : 0 < a) :
    (Real.sqrt (a / 2) : ℂ) * (Real.sqrt (b / 2) : ℂ) = (1 / 2 : ℂ) * (Real.sqrt (a * b) : ℂ) := by
  have hr : Real.sqrt (a / 2) * Real.sqrt (b / 2) = (1 / 2) * Real.sqrt (a * b) := by
    calc
      Real.sqrt (a / 2) * Real.sqrt (b / 2) =
          Real.sqrt ((a / 2) * (b / 2)) := (Real.sqrt_mul (by positivity) (b / 2)).symm
      _ = Real.sqrt ((1 / 4) * (a * b)) := by ring_nf
      _ = Real.sqrt (1 / 4) * Real.sqrt (a * b) := Real.sqrt_mul (by positivity) _
      _ = (1 / 2) * Real.sqrt (a * b) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    (Real.sqrt (a / 2) : ℂ) * (Real.sqrt (b / 2) : ℂ) =
        ((Real.sqrt (a / 2) * Real.sqrt (b / 2) : ℝ) : ℂ) := by push_cast; rfl
    _ = (((1 / 2) * Real.sqrt (a * b) : ℝ) : ℂ) := by rw [hr]
    _ = (1 / 2 : ℂ) * (Real.sqrt (a * b) : ℂ) := by push_cast; rfl

/-! ### Example 4.13: Parametric Pure State and Non-Positive Conditionals (`ex:noconditional`) -/

/-- Pure state vector $|\Psi(p)\rangle$ for $p \in (0, 1)$, $q = 1 - p$
(Example 4.13, Eq. 4.14). -/
@[expose] noncomputable def paramPureStateVec (p : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (Real.sqrt (p / 2) : ℂ)
  | (0, 1) => (Real.sqrt ((1 - p) / 2) : ℂ)
  | (1, 0) => -(Real.sqrt (p / 2) : ℂ)
  | (1, 1) => (Real.sqrt ((1 - p) / 2) : ℂ)

theorem paramPureStateVec_def :
    paramPureStateVec = fun (p : ℝ) (ij : Fin 2 × Fin 2) =>
      match ij with
      | (0, 0) => (Real.sqrt (p / 2) : ℂ)
      | (0, 1) => (Real.sqrt ((1 - p) / 2) : ℂ)
      | (1, 0) => -(Real.sqrt (p / 2) : ℂ)
      | (1, 1) => (Real.sqrt ((1 - p) / 2) : ℂ) := by
  ext p ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem paramPureStateVec_00 (p : ℝ) :
    paramPureStateVec p (0, 0) = (Real.sqrt (p / 2) : ℂ) := rfl

@[simp] theorem paramPureStateVec_01 (p : ℝ) :
    paramPureStateVec p (0, 1) = (Real.sqrt ((1 - p) / 2) : ℂ) := rfl

@[simp] theorem paramPureStateVec_10 (p : ℝ) :
    paramPureStateVec p (1, 0) = -(Real.sqrt (p / 2) : ℂ) := rfl

@[simp] theorem paramPureStateVec_11 (p : ℝ) :
    paramPureStateVec p (1, 1) = (Real.sqrt ((1 - p) / 2) : ℂ) := rfl

/-- Parametric rank-1 bipartite density matrix $\nu(p) = |\Psi(p)\rangle\langle\Psi(p)|$
for $p \in (0, 1)$ (Example 4.13, Eq. 4.14). -/
@[expose] noncomputable def paramDensity (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (paramPureStateVec p) (star (paramPureStateVec p))

theorem paramDensity_def :
    paramDensity = fun p => Matrix.vecMulVec (paramPureStateVec p) (star (paramPureStateVec p)) :=
  rfl

@[simp]
theorem paramDensity_apply (p : ℝ) (ij kl : Fin 2 × Fin 2) :
    paramDensity p ij kl = paramPureStateVec p ij * star (paramPureStateVec p kl) :=
  rfl

theorem paramDensity_posSemidef (p : ℝ) : (paramDensity p).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (paramPureStateVec p)

/-- Unit trace $\mathrm{Tr}(\nu(p)) = 1$ for $p \in (0, 1)$ (Example 4.13). -/
theorem paramDensity_trace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (paramDensity p).trace = 1 := by
  have hsp : (Real.sqrt (p / 2) : ℂ) * (Real.sqrt (p / 2) : ℂ) = (p / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq : (Real.sqrt ((1 - p) / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ) =
      ((1 - p) / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  simp only [Matrix.trace, Matrix.diag, paramDensity_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
    Complex.star_def, map_neg, Complex.conj_ofReal]
  linear_combination (2 : ℂ) * hsp + (2 : ℂ) * hsq

/-- Explicit $4 \times 4$ matrix entries of $\nu(p)$ (Example 4.13, Eq. 4.14). -/
theorem paramDensity_entries {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    let r : ℂ := (Real.sqrt (p * q) : ℂ)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun ij kl =>
        if ij.1 = 0 then
          if ij.2 = 0 then
            if kl.1 = 0 then (if kl.2 = 0 then (p : ℂ) else r)
            else (if kl.2 = 0 then -(p : ℂ) else r)
          else
            if kl.1 = 0 then (if kl.2 = 0 then r else (q : ℂ))
            else (if kl.2 = 0 then -r else (q : ℂ))
        else
          if ij.2 = 0 then
            if kl.1 = 0 then (if kl.2 = 0 then -(p : ℂ) else -r)
            else (if kl.2 = 0 then (p : ℂ) else -r)
          else
            if kl.1 = 0 then (if kl.2 = 0 then r else (q : ℂ))
            else (if kl.2 = 0 then -r else (q : ℂ))
    paramDensity p = ((1 / 2 : ℂ)) • M := by
  intro q r M
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hsp : (Real.sqrt (p / 2) : ℂ) * (Real.sqrt (p / 2) : ℂ) = (p / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq : (Real.sqrt (q / 2) : ℂ) * (Real.sqrt (q / 2) : ℂ) = (q / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hpq : (Real.sqrt (p / 2) : ℂ) * (Real.sqrt (q / 2) : ℂ) = (1 / 2 : ℂ) * r :=
    sqrt_half_mul_sqrt_half hp0
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [paramDensity_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, M, q, Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte,
      paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
      Complex.star_def, map_neg, Complex.conj_ofReal] <;>
    · first
      | linear_combination hsp
      | linear_combination -hsp
      | linear_combination hsq
      | linear_combination hpq
      | linear_combination -hpq

/-- Marginal density matrices $\rho(p) = \mathrm{Tr}_{\mathcal{B}}(\nu(p))$ and
$\sigma(p) = \mathrm{Tr}_{\mathcal{A}}(\nu(p))$ (Example 4.13, Eq. 4.14). -/
theorem paramDensity_marginals {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    Matrix.partialTraceRight (paramDensity p) =
      ((1 / 2 : ℂ)) • !![1, ((q - p : ℝ) : ℂ); ((q - p : ℝ) : ℂ), 1] ∧
    Matrix.partialTraceLeft (paramDensity p) =
      !![(p : ℂ), 0; 0, (q : ℂ)] := by
  intro q
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq_def : (q : ℂ) = 1 - (p : ℂ) := by simp [q]
  have hsp : (Real.sqrt (p / 2) : ℂ) * (Real.sqrt (p / 2) : ℂ) = (p / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq : (Real.sqrt ((1 - p) / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ) =
      ((1 - p) / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.partialTraceRight_apply, paramDensity_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
        Complex.star_def, map_neg, Complex.conj_ofReal, Complex.ofReal_sub] <;>
      · try rw [hq_def]
        first
        | linear_combination (1 : ℂ) * hsp + (1 : ℂ) * hsq
        | linear_combination -(1 : ℂ) * hsp + (1 : ℂ) * hsq
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.partialTraceLeft_apply, paramDensity_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one,
        paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      · try rw [hq_def]
        first
        | linear_combination (2 : ℂ) * hsp
        | linear_combination (2 : ℂ) * hsq
        | ring

private lemma paramSqrt_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((Real.sqrt (p / 2) : ℂ) ≠ 0 ∧ (Real.sqrt ((1 - p) / 2) : ℂ) ≠ 0) ∧
    ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt (p / 2) : ℂ) = (p / 2 : ℂ) ∧
     (Real.sqrt ((1 - p) / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ) = ((1 - p) / 2 : ℂ)) := by
  have hsp_sq : (Real.sqrt (p / 2) : ℂ) * (Real.sqrt (p / 2) : ℂ) = (p / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq_sq : (Real.sqrt ((1 - p) / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ) =
      ((1 - p) / 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  exact ⟨⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith)),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith))⟩,
    ⟨hsp_sq, hsq_sq⟩⟩

/-- Inverses of the marginal density matrices $\rho(p)^{-1}$ and $\sigma(p)^{-1}$
(Example 4.13, line 1422). -/
theorem paramDensity_marginals_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    (Matrix.partialTraceRight (paramDensity p))⁻¹ =
      ((1 / (2 * p * q) : ℝ) : ℂ) •
        !![1, ((p - q : ℝ) : ℂ); ((p - q : ℝ) : ℂ), 1] ∧
    (Matrix.partialTraceLeft (paramDensity p))⁻¹ =
      !![((p⁻¹ : ℝ) : ℂ), 0; 0, ((q⁻¹ : ℝ) : ℂ)] := by
  intro q
  obtain ⟨hρ_eq, hσ_eq⟩ := paramDensity_marginals hp0 hp1
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hp_ne_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hq_ne_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine ⟨?_, ?_⟩
  · refine (pmat2_mul_eq_one ?_).2
    rw [hρ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat] <;>
      field_simp [hp_ne_c, hq_ne_c] <;>
      simp only [q, Complex.ofReal_sub, Complex.ofReal_one] <;>
      ring
  · refine (pmat2_mul_eq_one ?_).2
    rw [hσ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_inv] <;>
      field_simp [hp_ne_c, hq_ne_c] <;>
      (try dsimp only [q]) <;>
      ring

/-- **Example 4.13 (explicit conditional formulas, Eqs. 4.15–4.17)**: for $p \in (0, 1)$,
$q = 1 - p$, explicit $2 \times 2$ matrix formulas for $F(B)$, $G^*(B)$, $G(A)$, and $F^*(A)$. -/
theorem ex4_13_explicit_formulas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (B A : Matrix (Fin 2) (Fin 2) ℂ) :
    let q := 1 - p
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let σ := Matrix.partialTraceLeft (paramDensity p)
    let F := matrixConditionalYLin (paramDensity p) ρ
    let G := matrixConditionalXLin (paramDensity p) σ
    let aB := B 0 0; let bB := B 0 1; let cB := B 1 0; let dB := B 1 1
    let aA := A 0 0; let bA := A 0 1; let cA := A 1 0; let dA := A 1 1
    let spq : ℂ := (Real.sqrt (p * q) : ℂ)
    let sp_q : ℂ := (Real.sqrt (p / q) : ℂ)
    let sq_p : ℂ := (Real.sqrt (q / p) : ℂ)
    F B = ((1 / 2 : ℂ)) • !![
        aB + dB + ((p : ℂ) * cB + (q : ℂ) * bB) / spq,
        dB - aB + ((p : ℂ) * cB - (q : ℂ) * bB) / spq;
        dB - aB + ((q : ℂ) * bB - (p : ℂ) * cB) / spq,
        aB + dB - ((p : ℂ) * cB + (q : ℂ) * bB) / spq] ∧
    Matrix.adjointMap G B = ((1 / 2 : ℂ)) • !![
        aB + dB + ((p : ℂ) * bB + (q : ℂ) * cB) / spq,
        dB - aB + ((q : ℂ) * cB - (p : ℂ) * bB) / spq;
        dB - aB + ((p : ℂ) * bB - (q : ℂ) * cB) / spq,
        aB + dB - ((p : ℂ) * bB + (q : ℂ) * cB) / spq] ∧
    G A = ((1 / 2 : ℂ)) • !![
        aA - bA - cA + dA, sq_p * (aA - bA + cA - dA);
        sp_q * (aA + bA - cA - dA), aA + bA + cA + dA] ∧
    Matrix.adjointMap F A = ((1 / 2 : ℂ)) • !![
        aA - bA - cA + dA, sp_q * (aA - bA + cA - dA);
        sq_p * (aA + bA - cA - dA), aA + bA + cA + dA] := by
  intro q ρ σ F G aB bB cB dB aA bA cA dA spq sp_q sq_p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hspq_ne : spq ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos hp0 hq0))
  have hspq_sq : spq ^ 2 = (p : ℂ) * (q : ℂ) := by
    rw [sq]
    dsimp only [spq]
    exact_mod_cast Real.mul_self_sqrt (mul_pos hp0 hq0).le
  have hsp_q : sp_q = spq / (q : ℂ) := (sqrt_mul_div_left hp0 hq0).symm
  have hsq_p : sq_p = spq / (p : ℂ) := (sqrt_mul_div_right hp0 hq0).symm
  have hq_sub : (q : ℂ) = 1 - (p : ℂ) := by simp [q]
  have h1p_ne : (1 - (p : ℂ)) ≠ 0 := by rw [← hq_sub]; exact hq_ne
  have hr_eq : (Real.sqrt (p * (1 - p)) : ℂ) = spq := rfl
  obtain ⟨hρ_inv, hσ_inv⟩ := paramDensity_marginals_inv hp0 hp1
  have hnu := paramDensity_entries hp0 hp1
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [F, ρ, aB, bB, cB, dB]
    rw [matrixConditionalYLin_apply, hρ_inv, hnu, hr_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat] <;>
      field_simp [hp_ne, hq_ne, h1p_ne, hspq_ne] <;>
      ring_nf <;>
      simp only [hspq_sq, hq_sub] <;>
      ring
  · dsimp only [G, σ, aB, bB, cB, dB]
    rw [adjointMap_matrixConditionalXLin, hσ_inv, hnu, hr_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, Complex.ofReal_inv,
        Complex.ofReal_sub, Complex.ofReal_one] <;>
      field_simp [hp_ne, hq_ne, h1p_ne, hspq_ne] <;>
      ring_nf <;>
      simp only [hspq_sq, hq_sub] <;>
      ring
  · dsimp only [G, σ, aA, bA, cA, dA]
    rw [matrixConditionalXLin_apply, hσ_inv, hnu, hr_eq, hsp_q, hsq_p]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, Complex.ofReal_inv,
        Complex.ofReal_sub, Complex.ofReal_one] <;>
      field_simp [hp_ne, hq_ne, h1p_ne, hspq_ne] <;>
      (try rw [hq_sub]) <;>
      ring
  · dsimp only [F, ρ, aA, bA, cA, dA]
    rw [adjointMap_matrixConditionalYLin, hρ_inv, hnu, hr_eq, hsp_q, hsq_p]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat] <;>
      field_simp [hp_ne, hq_ne, h1p_ne, hspq_ne] <;>
      (try rw [hq_sub]) <;>
      ring

/-- **Example 4.13 (`ex:noconditional`)**: when $p \ne \frac{1}{2}$ (with $p \in (0, 1)$),
neither $F_p$ nor $G_p$ is $*$-preserving, and hence neither is a positive map. -/
theorem ex4_13_not_starPreserving_not_positive {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_ne : p ≠ 1 / 2) :
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let σ := Matrix.partialTraceLeft (paramDensity p)
    let F := matrixConditionalYLin (paramDensity p) ρ
    let G := matrixConditionalXLin (paramDensity p) σ
    ¬ Matrix.IsStarPreservingMap F ∧
    ¬ Matrix.IsPositiveMap F ∧
    ¬ Matrix.IsStarPreservingMap G ∧
    ¬ Matrix.IsPositiveMap G := by
  intro ρ σ F G
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hspq_ne : (Real.sqrt (p * (1 - p)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos hp0 hq0))
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hE01_dag : E01ᴴ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E01]
  have hF_not_star : ¬ Matrix.IsStarPreservingMap F := by
    intro hstar
    have h00 := congrFun (congrFun ((Matrix.isStarPreservingMap_iff).mp hstar E01) 0) 0
    have hF1 := (ex4_13_explicit_formulas hp0 hp1 E01ᴴ 1).1
    have hF2 := (ex4_13_explicit_formulas hp0 hp1 E01 1).1
    dsimp only [F, ρ] at h00
    rw [hF1, hE01_dag] at h00
    simp only [Matrix.conjTranspose_apply, hF2, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, E01] at h00
    simp only [mul_one, mul_zero, add_zero, zero_add, star_mul', star_div₀,
      Complex.star_def, Complex.conj_ofReal, star_one, star_ofNat] at h00
    have hpq_eq : (p : ℂ) = ((1 - p : ℝ) : ℂ) := by
      have h1 : ((p : ℂ) - ((1 - p : ℝ) : ℂ)) / (2 * (Real.sqrt (p * (1 - p)) : ℂ)) = 0 := by
        linear_combination h00
      have h2 : (2 : ℂ) * (Real.sqrt (p * (1 - p)) : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) hspq_ne
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right h2)
    have hp_r : p = 1 - p := Complex.ofReal_injective hpq_eq
    exact hp_ne (by linarith)
  have hG_not_star : ¬ Matrix.IsStarPreservingMap G := by
    intro hstar
    have h01 := congrFun (congrFun ((Matrix.isStarPreservingMap_iff).mp hstar E01) 0) 1
    have hG1 := (ex4_13_explicit_formulas hp0 hp1 1 E01ᴴ).2.2.1
    have hG2 := (ex4_13_explicit_formulas hp0 hp1 1 E01).2.2.1
    dsimp only [G, σ] at h01
    rw [hG1, hE01_dag] at h01
    simp only [Matrix.conjTranspose_apply, hG2, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, E01] at h01
    simp only [mul_one, zero_add, sub_zero, star_mul',
      Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat] at h01
    have hsqrt_eq : Real.sqrt ((1 - p) / p) = Real.sqrt (p / (1 - p)) := by
      have h1 : (1 / 2 : ℂ) * ((Real.sqrt ((1 - p) / p) : ℂ) -
          (Real.sqrt (p / (1 - p)) : ℂ)) = 0 := by
        linear_combination h01
      have h2 : (Real.sqrt ((1 - p) / p) : ℂ) = (Real.sqrt (p / (1 - p)) : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
      exact Complex.ofReal_injective h2
    have hratio : (1 - p) / p = p / (1 - p) := by
      have hsq1 := congrArg (fun x => x ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt (div_nonneg hq0.le hp0.le),
        Real.sq_sqrt (div_nonneg hp0.le hq0.le)] at hsq1
    have hpq_sq : (1 - p) ^ 2 = p ^ 2 := by
      have hp_r : p ≠ 0 := hp0.ne'
      have hq_r : 1 - p ≠ 0 := hq0.ne'
      field_simp [hp_r, hq_r] at hratio
      linarith
    exact hp_ne (by nlinarith)
  exact ⟨hF_not_star, fun hpos => hF_not_star hpos.isStarPreservingMap,
    hG_not_star, fun hpos => hG_not_star hpos.isStarPreservingMap⟩

/-- **Example 4.13 (`ex:noconditional`, Eq. 4.18)**: when $p = q = \frac{1}{2}$, the marginals
are $\rho = \sigma = \frac{1}{2}\mathds{1}_2$, the conditionals act by transposed unitary
conjugation $F(B) = U_F B^T U_F^{\dagger}$ and $G(A) = U_G A^T U_G^{\dagger}$ (sending rank-1
matrices $v v^{\dagger}$ to rank-1 positive semidefinite matrices), and hence $F, G, F^*, G^*$
are all positive linear maps. -/
theorem ex4_13_positive_at_half :
    let ν := paramDensity (1 / 2)
    let ρ := Matrix.partialTraceRight ν
    let σ := Matrix.partialTraceLeft ν
    let F := matrixConditionalYLin ν ρ
    let G := matrixConditionalXLin ν σ
    let U_F := (1 / Real.sqrt 2 : ℂ) • !![1, 1; -1, 1]
    let U_G := (1 / Real.sqrt 2 : ℂ) • !![1, -1; 1, 1]
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ, F B = U_F * B.transpose * U_Fᴴ) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, G A = U_G * A.transpose * U_Gᴴ) ∧
    (∀ v : Fin 2 → ℂ,
      let w_F : Fin 2 → ℂ := ![star (v 0) + star (v 1), star (v 1) - star (v 0)]
      let w_G : Fin 2 → ℂ := ![star (v 0) - star (v 1), star (v 0) + star (v 1)]
      F (Matrix.vecMulVec v (star v)) = ((1 / 2 : ℂ)) • Matrix.vecMulVec w_F (star w_F) ∧
      G (Matrix.vecMulVec v (star v)) = ((1 / 2 : ℂ)) • Matrix.vecMulVec w_G (star w_G)) ∧
    Matrix.IsPositiveMap F ∧ Matrix.IsPositiveMap G ∧
    Matrix.IsPositiveMap (Matrix.adjointMap F) ∧ Matrix.IsPositiveMap (Matrix.adjointMap G) := by
  intro ν ρ σ F G U_F U_G
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt_half_mul :
      (Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt_div_one :
      (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)) : ℂ) = 1 := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one]
  have hsqrt_div_one' :
      (Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 / 2)) : ℂ) = 1 := by
    rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one]
  have hUF_conj : U_Fᴴ = (1 / Real.sqrt 2 : ℂ) • !![1, -1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_F]
  have hUG_conj : U_Gᴴ = (1 / Real.sqrt 2 : ℂ) • !![1, 1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_G]
  have hF_formula : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, F B = U_F * B.transpose * U_Fᴴ := by
    intro B
    have hF := (ex4_13_explicit_formulas hp0 hp1 B 1).1
    dsimp only [F, ρ, ν]
    rw [hF, hsqrt_half_mul, hUF_conj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, U_F,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_ofNat] <;>
      field_simp [hsqrt2_ne] <;>
      simp only [hsqrt2_sq] <;>
      ring
  have hG_formula : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, G A = U_G * A.transpose * U_Gᴴ := by
    intro A
    have hG := (ex4_13_explicit_formulas hp0 hp1 1 A).2.2.1
    dsimp only [G, σ, ν]
    rw [hG, hsqrt_div_one, hsqrt_div_one', hUG_conj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, U_G] <;>
      field_simp [hsqrt2_ne] <;>
      simp only [hsqrt2_sq] <;>
      ring
  have hrank1 : ∀ v : Fin 2 → ℂ,
      let w_F : Fin 2 → ℂ := ![star (v 0) + star (v 1), star (v 1) - star (v 0)]
      let w_G : Fin 2 → ℂ := ![star (v 0) - star (v 1), star (v 0) + star (v 1)]
      F (Matrix.vecMulVec v (star v)) = ((1 / 2 : ℂ)) • Matrix.vecMulVec w_F (star w_F) ∧
      G (Matrix.vecMulVec v (star v)) = ((1 / 2 : ℂ)) • Matrix.vecMulVec w_G (star w_G) := by
    intro v w_F w_G
    refine ⟨?_, ?_⟩
    · rw [hF_formula, hUF_conj]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, U_F, w_F,
          star_add, star_sub, star_star] <;>
        field_simp [hsqrt2_ne] <;>
        simp only [hsqrt2_sq] <;>
        ring
    · rw [hG_formula, hUG_conj]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, U_G, w_G,
          star_add, star_sub, star_star] <;>
        field_simp [hsqrt2_ne] <;>
        simp only [hsqrt2_sq] <;>
        ring
  have hF_pos : Matrix.IsPositiveMap F := by
    intro B hB
    rw [hF_formula B]
    exact hB.transpose.mul_mul_conjTranspose_same U_F
  have hG_pos : Matrix.IsPositiveMap G := by
    intro A hA
    rw [hG_formula A]
    exact hA.transpose.mul_mul_conjTranspose_same U_G
  exact ⟨hF_formula, hG_formula, hrank1, hF_pos, hG_pos, hF_pos.adjointMap, hG_pos.adjointMap⟩

section

open CategoryTheory MonoidalCategory

/-- **Example 4.13 (uniqueness of $F$ and $G$, `ex:noconditional`)**: since for $p \in (0, 1)$
the marginal density matrices $\rho = \mathrm{Tr}_{\mathcal{B}}(\nu(p))$ and
$\sigma = \mathrm{Tr}_{\mathcal{A}}(\nu(p))$ are invertible (`IsUnit ρ.det`, `IsUnit σ.det`),
`matrix_conditional_unique` (Corollary 4.5) identifies `matrixConditionalYLin (paramDensity p) ρ`
and `matrixConditionalXLin (paramDensity p) σ` as the underlying linear maps of the unique
$A$- and $B$-conditionals of the parametric state $\zeta = \mathrm{Tr}(\nu(p)\,\cdot\,)$. -/
theorem ex4_13_conditional_isUnique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let A : MatrixAlgOpObj.{0} := MatrixAlgOpObj.mk (Fin 2)
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let σ := Matrix.partialTraceLeft (paramDensity p)
    let ζ := stateOfDensity (A ⊗ A) (paramDensity p) (paramDensity_trace hp0 hp1)
    IsUnit ρ.det ∧
    IsUnit σ.det ∧
    ∃ (F G : A ⟶ A),
      F.toLinearMap = matrixConditionalYLin (paramDensity p) ρ ∧
      G.toLinearMap = matrixConditionalXLin (paramDensity p) σ ∧
      (∀ F' : A ⟶ A, IsXConditional ζ F' ↔ F' = F) ∧
      (∀ G' : A ⟶ A, IsYConditional ζ G' ↔ G' = G) := by
  intro A ρ σ ζ
  obtain ⟨hρ_eq, hσ_eq⟩ := paramDensity_marginals hp0 hp1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hq_ne : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hρ_det : ρ.det = (p : ℂ) * ((1 - p : ℝ) : ℂ) := by
    dsimp only [ρ]
    rw [hρ_eq, Matrix.det_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hσ_det : σ.det = (p : ℂ) * ((1 - p : ℝ) : ℂ) := by
    dsimp only [σ]
    rw [hσ_eq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero]
  have hρ : IsUnit ρ.det := by
    rw [hρ_det]
    exact (mul_ne_zero hp_ne hq_ne).isUnit
  have hσ : IsUnit σ.det := by
    rw [hσ_det]
    exact (mul_ne_zero hp_ne hq_ne).isUnit
  exact ⟨hρ, hσ,
    matrix_conditional_unique A A (paramDensity p) (paramDensity_trace hp0 hp1) hρ hσ⟩

end

/-! ### Example 5.10: Commutants and Conditional Domains (`ex:conditionaldomains`) -/

/-- **Example 5.10 (`ex:conditionaldomains`, Eqs. 5.11–5.12)**: for $p \in (0, 1)$ with
$p \ne \frac{1}{2}$, the commutants and conditional domains of $\nu(p)$ are
$\mathcal{A}_{\rho(p)^c} = \mathcal{A}_{\nu(p)} =
\left\{\begin{bmatrix}a & b \\ b & a\end{bmatrix}\right\}$
and $\mathcal{B}_{\sigma(p)^c} = \mathcal{B}_{\nu(p)} =
\left\{\begin{bmatrix}a & 0 \\ 0 & d\end{bmatrix}\right\}$. -/
theorem ex5_10_commutants_and_domains {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_ne : p ≠ 1 / 2) :
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let σ := Matrix.partialTraceLeft (paramDensity p)
    let hρ : ρ.IsHermitian := (paramDensity_posSemidef p).partialTraceRight.isHermitian
    let hσ : σ.IsHermitian := (paramDensity_posSemidef p).partialTraceLeft.isHermitian
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A ∈ commutantSubalgebra ρ hρ ↔ A 0 0 = A 1 1 ∧ A 0 1 = A 1 0) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      B ∈ commutantSubalgebra σ hσ ↔ B 0 1 = 0 ∧ B 1 0 = 0) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      B ∈ conditionalDomainRight (paramDensity p) (paramDensity_posSemidef p).isHermitian
        ρ hρ rfl ↔ B 0 1 = 0 ∧ B 1 0 = 0) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A ∈ conditionalDomainLeft (paramDensity p) (paramDensity_posSemidef p).isHermitian
        σ hσ rfl ↔ A 0 0 = A 1 1 ∧ A 0 1 = A 1 0) := by
  intro ρ σ hρ hσ
  obtain ⟨hρ_eq, hσ_eq⟩ := paramDensity_marginals hp0 hp1
  obtain ⟨⟨hsp_ne, hsq_ne⟩, _⟩ := paramSqrt_props hp0 hp1
  have h12p : ((1 - 2 * p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h => hp_ne (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    dsimp only [ρ]
    rw [mem_commutantSubalgebra, hρ_eq]
    constructor
    · intro hcomm
      have e00 := congrFun (congrFun hcomm 0) 0
      have e01 := congrFun (congrFun hcomm 0) 1
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e00 e01
      have h10 : ((1 - 2 * p : ℝ) : ℂ) * (A 1 0 - A 0 1) = 0 := by
        push_cast at e00 ⊢; linear_combination 2 * e00
      have h00 : ((1 - 2 * p : ℝ) : ℂ) * (A 1 1 - A 0 0) = 0 := by
        push_cast at e01 ⊢; linear_combination 2 * e01
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h00).resolve_left h12p)).symm,
        (sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left h12p)).symm⟩
    · rintro ⟨hdiag, hoff⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hdiag, hoff] <;> ring
  · intro B
    dsimp only [σ]
    rw [mem_commutantSubalgebra, hσ_eq]
    constructor
    · intro hcomm
      have e01 := congrFun (congrFun hcomm 0) 1
      have e10 := congrFun (congrFun hcomm 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e01 e10
      have h01 : ((1 - 2 * p : ℝ) : ℂ) * B 0 1 = 0 := by
        push_cast at e01 ⊢; linear_combination -e01
      have h10 : ((1 - 2 * p : ℝ) : ℂ) * B 1 0 = 0 := by
        push_cast at e10 ⊢; linear_combination e10
      exact ⟨(mul_eq_zero.mp h01).resolve_left h12p, (mul_eq_zero.mp h10).resolve_left h12p⟩
    · rintro ⟨h01, h10⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring
  · intro B
    dsimp only [ρ]
    rw [mem_conditionalDomainRight, hρ_eq]
    constructor
    · intro hcomm
      have e00 := congrFun (congrFun hcomm 0) 0
      have e01 := congrFun (congrFun hcomm 0) 1
      simp only [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
        paramDensity_apply,
        paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_one, mul_zero, one_mul, zero_mul, Complex.star_def, Complex.conj_ofReal,
        map_neg] at e00 e01
      have hsum : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) * (B 1 0 - B 0 1) = 0 := by
        push_cast at e00 ⊢; linear_combination -e00
      have hdiff : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) * (B 1 0 + B 0 1) = 0 := by
        push_cast at e01 ⊢; linear_combination -e01
      have hpre : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) ≠ 0 :=
        mul_ne_zero h12p (mul_ne_zero hsp_ne hsq_ne)
      have hsub0 : B 1 0 - B 0 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hpre
      have hadd0 : B 1 0 + B 0 1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hpre
      constructor
      · linear_combination (hadd0 - hsub0) / 2
      · linear_combination (hadd0 + hsub0) / 2
    · rintro ⟨h01, h10⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.isValue, Complex.conj_ofReal, h01, h10] <;>
        ring
  · intro A
    dsimp only [σ]
    rw [mem_conditionalDomainLeft, hσ_eq]
    constructor
    · intro hcomm
      have e01 := congrFun (congrFun hcomm 0) 1
      have e10 := congrFun (congrFun hcomm 1) 0
      simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        paramDensity_apply,
        paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        mul_one, mul_zero, zero_mul, Complex.star_def, Complex.conj_ofReal, map_neg] at e01 e10
      have hpre : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) ≠ 0 :=
        mul_ne_zero h12p (mul_ne_zero hsp_ne hsq_ne)
      have h1 : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) *
          (A 0 0 - A 0 1 + A 1 0 - A 1 1) = 0 := by
        push_cast at e01 ⊢; linear_combination -e01
      have h2 : ((1 - 2 * p : ℝ) : ℂ) *
          ((Real.sqrt (p / 2) : ℂ) * (Real.sqrt ((1 - p) / 2) : ℂ)) *
          (A 0 0 + A 0 1 - A 1 0 - A 1 1) = 0 := by
        push_cast at e10 ⊢; linear_combination e10
      have hlin1 : A 0 0 - A 0 1 + A 1 0 - A 1 1 = 0 := (mul_eq_zero.mp h1).resolve_left hpre
      have hlin2 : A 0 0 + A 0 1 - A 1 0 - A 1 1 = 0 := (mul_eq_zero.mp h2).resolve_left hpre
      constructor
      · linear_combination (hlin1 + hlin2) / 2
      · linear_combination (hlin2 - hlin1) / 2
    · rintro ⟨hdiag, hoff⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.isValue, Complex.conj_ofReal, hdiag, hoff] <;>
        ring

/-! ### Example 5.14: Inference Inside and Outside the Conditional Domain -/

/-- Hadamard basis state $|+\rangle = \frac{1}{\sqrt{2}}(|\uparrow\rangle + |\downarrow\rangle)$
(Example 5.14). -/
@[expose] noncomputable def ketPlus : Fin 2 → ℂ :=
  (1 / Real.sqrt 2 : ℂ) • ![1, 1]

theorem ketPlus_def : ketPlus = (1 / Real.sqrt 2 : ℂ) • (![1, 1] : Fin 2 → ℂ) :=
  rfl

@[simp]
theorem ketPlus_apply (i : Fin 2) :
    ketPlus i = (1 / Real.sqrt 2 : ℂ) * (![1, 1] : Fin 2 → ℂ) i :=
  rfl

/-- Hadamard basis state $|-\rangle = \frac{1}{\sqrt{2}}(|\uparrow\rangle - |\downarrow\rangle)$
(Example 5.14). -/
@[expose] noncomputable def ketMinus : Fin 2 → ℂ :=
  (1 / Real.sqrt 2 : ℂ) • ![1, -1]

theorem ketMinus_def : ketMinus = (1 / Real.sqrt 2 : ℂ) • (![1, -1] : Fin 2 → ℂ) :=
  rfl

@[simp]
theorem ketMinus_apply (i : Fin 2) :
    ketMinus i = (1 / Real.sqrt 2 : ℂ) * (![1, -1] : Fin 2 → ℂ) i :=
  rfl

/-- Wave-collapse decomposition $|\Psi(p)\rangle = \sqrt{p}|-\uparrow\rangle +
\sqrt{q}|+\downarrow\rangle$ for $p \in (0, 1)$, $q = 1 - p$ (Example 5.14). -/
theorem paramPureStateVec_wave_collapse {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    paramPureStateVec p = fun ij =>
      (Real.sqrt p : ℂ) * ketMinus ij.1 * (if ij.2 = 0 then 1 else 0) +
      (Real.sqrt (1 - p) : ℂ) * ketPlus ij.1 * (if ij.2 = 1 then 1 else 0) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hsp : Real.sqrt (p / 2) = Real.sqrt p / Real.sqrt 2 := Real.sqrt_div hp0.le 2
  have hsq : Real.sqrt ((1 - p) / 2) = Real.sqrt (1 - p) / Real.sqrt 2 := Real.sqrt_div hq0.le 2
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      paramPureStateVec_00, paramPureStateVec_01, paramPureStateVec_10, paramPureStateVec_11,
      ketPlus_apply, ketMinus_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hsp, hsq, Complex.ofReal_div] <;>
    ring

private lemma param_Fstar_projMinus {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let Fstar := Matrix.adjointMap (matrixConditionalYLin (paramDensity p) ρ)
    Fstar (((1 / 2 : ℂ)) • !![1, -1; -1, 1]) = !![(1 : ℂ), 0; 0, 0] := by
  intro ρ Fstar
  let projMinus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • !![1, -1; -1, 1]
  have hFstar := (ex4_13_explicit_formulas hp0 hp1 1 projMinus).2.2.2
  dsimp only [Fstar, ρ]
  rw [hFstar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [projMinus, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring

/-- **Example 5.14 (`ex:Bobinfersoutsideconditionaldomain`,
`conditionals_arXiv_v3.tex:1603-1609`)**:
1. $|-\rangle\langle -| \in \mathcal{A}_{\rho(p)^c}$ and $F_p^*(|-\rangle\langle -|) =
   |\uparrow\rangle\langle\uparrow|$.
2. $|\uparrow\rangle\langle\uparrow| \notin \mathcal{A}_{\rho(p)^c}$ and
   $F_p^*(|\uparrow\rangle\langle\uparrow|) = \frac{1}{2}
   \begin{bmatrix}1 & \sqrt{p/q} \\ \sqrt{q/p} & 1\end{bmatrix}$ is an idempotent ($P^2 = P$)
   non-Hermitian projection onto $\mathrm{span}\{\sqrt{p}|\uparrow\rangle +
   \sqrt{q}|\downarrow\rangle\}$
   when $p \ne \frac{1}{2}$. -/
theorem ex5_14_inference_inside_and_outside {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_ne : p ≠ 1 / 2) :
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let hρ : ρ.IsHermitian := (paramDensity_posSemidef p).partialTraceRight.isHermitian
    let Fstar := Matrix.adjointMap (matrixConditionalYLin (paramDensity p) ρ)
    let projMinus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • !![1, -1; -1, 1]
    let projUp : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let w : Fin 2 → ℂ := ![(Real.sqrt p : ℂ), (Real.sqrt (1 - p) : ℂ)]
    projMinus ∈ commutantSubalgebra ρ hρ ∧
    Fstar projMinus = projUp ∧
    projUp ∉ commutantSubalgebra ρ hρ ∧
    Fstar projUp = ((1 / 2 : ℂ)) •
      !![1, (Real.sqrt (p / (1 - p)) : ℂ); (Real.sqrt ((1 - p) / p) : ℂ), 1] ∧
    Fstar projUp * Fstar projUp = Fstar projUp ∧
    ¬ (Fstar projUp).IsHermitian ∧
    ((Fstar projUp).mulVec w = w ∧ ∀ v : Fin 2 → ℂ, ∃ c : ℂ, (Fstar projUp).mulVec v = c • w) := by
  intro ρ hρ Fstar projMinus projUp w
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hcomm_iff := (ex5_10_commutants_and_domains hp0 hp1 hp_ne).1
  have hFstar_minus : Fstar projMinus = projUp := param_Fstar_projMinus hp0 hp1
  have hFstar_up : Fstar projUp = ((1 / 2 : ℂ)) •
      !![1, (Real.sqrt (p / (1 - p)) : ℂ); (Real.sqrt ((1 - p) / p) : ℂ), 1] := by
    have hFstar := (ex4_13_explicit_formulas hp0 hp1 1 projUp).2.2.2
    dsimp only [Fstar, ρ]
    rw [hFstar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projUp, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      ring
  have hprod_sqrt :
      (Real.sqrt (p / (1 - p)) : ℂ) * (Real.sqrt ((1 - p) / p) : ℂ) = 1 := by
    have hr : Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hp0.le hq0.le)]
      have hp_r : p ≠ 0 := hp0.ne'
      have hq_r : 1 - p ≠ 0 := hq0.ne'
      rw [show (p / (1 - p)) * ((1 - p) / p) = 1 by field_simp [hp_r, hq_r], Real.sqrt_one]
    exact_mod_cast hr
  have hprod_sqrt' :
      (Real.sqrt ((1 - p) / p) : ℂ) * (Real.sqrt (p / (1 - p)) : ℂ) = 1 := by
    rw [mul_comm]; exact hprod_sqrt
  have hsp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp0)
  have hsq_ne : (Real.sqrt (1 - p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq0)
  have hdiv_pq : (Real.sqrt (p / (1 - p)) : ℂ) = (Real.sqrt p : ℂ) / (Real.sqrt (1 - p) : ℂ) := by
    exact_mod_cast Real.sqrt_div hp0.le (1 - p)
  have hdiv_qp : (Real.sqrt ((1 - p) / p) : ℂ) = (Real.sqrt (1 - p) : ℂ) / (Real.sqrt p : ℂ) := by
    exact_mod_cast Real.sqrt_div hq0.le p
  refine ⟨?_, hFstar_minus, ?_, hFstar_up, ?_, ?_, ?_⟩
  · rw [hcomm_iff]
    simp [projMinus]
  · rw [hcomm_iff]
    intro ⟨hdiag, _⟩
    simp [projUp] at hdiag
  · rw [hFstar_up]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · linear_combination (1 / 4 : ℂ) * hprod_sqrt
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * hprod_sqrt'
  · intro hherm
    have e01 := congrFun (congrFun hherm.eq 0) 1
    rw [hFstar_up] at e01
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_mul', Complex.star_def, Complex.conj_ofReal, star_div₀,
      star_one, star_ofNat] at e01
    have hsqrt_eq : Real.sqrt ((1 - p) / p) = Real.sqrt (p / (1 - p)) := by
      have h1 : (1 / 2 : ℂ) * ((Real.sqrt ((1 - p) / p) : ℂ) -
          (Real.sqrt (p / (1 - p)) : ℂ)) = 0 := by
        linear_combination e01
      have h2 : (Real.sqrt ((1 - p) / p) : ℂ) = (Real.sqrt (p / (1 - p)) : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
      exact Complex.ofReal_injective h2
    have hratio : (1 - p) / p = p / (1 - p) := by
      have hsq1 := congrArg (fun x => x ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt (div_nonneg hq0.le hp0.le),
        Real.sq_sqrt (div_nonneg hp0.le hq0.le)] at hsq1
    have hpq_sq : (1 - p) ^ 2 = p ^ 2 := by
      have hp_r : p ≠ 0 := hp0.ne'
      have hq_r : 1 - p ≠ 0 := hq0.ne'
      field_simp [hp_r, hq_r] at hratio
      linarith
    exact hp_ne (by nlinarith)
  · have hmulVec_eq : ∀ v : Fin 2 → ℂ, (Fstar projUp).mulVec v =
        ((1 / 2 : ℂ) * (v 0 / (Real.sqrt p : ℂ) + v 1 / (Real.sqrt (1 - p) : ℂ))) • w := by
      intro v
      rw [hFstar_up, hdiv_pq, hdiv_qp]
      ext i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
          Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, w] <;>
        field_simp [hsp_ne, hsq_ne]
    refine ⟨?_, fun v => ⟨_, hmulVec_eq v⟩⟩
    rw [hmulVec_eq w]
    have hc : (1 / 2 : ℂ) * (w 0 / (Real.sqrt p : ℂ) + w 1 / (Real.sqrt (1 - p) : ℂ)) = 1 := by
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hsp_ne, hsq_ne]
      ring
    rw [hc, one_smul]

/-- **Example 5.14 (orthogonal projection at $p = \frac{1}{2}$, line 1608)**: when
$p = \frac{1}{2}$,
$F_{1/2}^*(|\uparrow\rangle\langle\uparrow|) = \frac{1}{2}\begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix}
= |+\rangle\langle +|$, which is Hermitian, idempotent, positive semidefinite, and trace $1$. -/
theorem ex5_14_orthogonal_at_half :
    let ρ := Matrix.partialTraceRight (paramDensity (1 / 2))
    let Fstar := Matrix.adjointMap (matrixConditionalYLin (paramDensity (1 / 2)) ρ)
    let projUp : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let projPlus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • !![1, 1; 1, 1]
    Fstar projUp = projPlus ∧
    projPlus = Matrix.vecMulVec ketPlus (star ketPlus) ∧
    (Fstar projUp).IsHermitian ∧
    Fstar projUp * Fstar projUp = Fstar projUp ∧
    (Fstar projUp).PosSemidef ∧
    (Fstar projUp).trace = 1 := by
  intro ρ Fstar projUp projPlus
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsqrt_div_one :
      (Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)) : ℂ) = 1 := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one]
  have hsqrt_div_one' :
      (Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 / 2)) : ℂ) = 1 := by
    rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one]
  have hFstar_eq : Fstar projUp = projPlus := by
    have hFstar := (ex4_13_explicit_formulas hp0 hp1 1 projUp).2.2.2
    dsimp only [Fstar, ρ]
    rw [hFstar, hsqrt_div_one, hsqrt_div_one']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projUp, projPlus, Matrix.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      ring
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hprojPlus_vec : projPlus = Matrix.vecMulVec ketPlus (star ketPlus) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projPlus, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ketPlus_apply, star_mul', star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal] <;>
      field_simp [hsqrt2_ne] <;>
      simp only [hsqrt2_sq]
  have hpsd : (Fstar projUp).PosSemidef := by
    rw [hFstar_eq, hprojPlus_vec]
    exact Matrix.posSemidef_vecMulVec_self_star ketPlus
  have hidem : Fstar projUp * Fstar projUp = Fstar projUp := by
    rw [hFstar_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projPlus, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      norm_num
  have htr : (Fstar projUp).trace = 1 := by
    rw [hFstar_eq]
    simp only [projPlus, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  exact ⟨hFstar_eq, hprojPlus_vec, hpsd.isHermitian, hidem, hpsd, htr⟩

/-- **Example 5.14 (Leifer–Spekkens acausal belief propagation, line 1608)**: for all
$p \in (0, 1)$, the acausal belief propagation map sends $|-\rangle\langle -|$ to
$|\uparrow\rangle\langle\uparrow|$ and sends $|\uparrow\rangle\langle\uparrow|$ to
$|+\rangle\langle +| = \frac{1}{2}\begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix}$. -/
theorem ex5_14_acausalBeliefProp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ρ := Matrix.partialTraceRight (paramDensity p)
    let projMinus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • !![1, -1; -1, 1]
    let projUp : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    acausalBeliefPropLin (paramDensity p) ρ projMinus = projUp ∧
    acausalBeliefPropLin (paramDensity p) ρ projUp = ((1 / 2 : ℂ)) • !![1, 1; 1, 1] := by
  intro ρ projMinus projUp
  set q := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hsp_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp0)
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq0)
  have hsp_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt hp0.le
  have hsq_sq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt hq0.le
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  let projPlus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • !![1, 1; 1, 1]
  have hPminus_vec : projMinus = Matrix.vecMulVec ketMinus (star ketMinus) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projMinus, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ketMinus_apply, star_mul', star_div₀, star_one, star_neg,
        Complex.star_def, Complex.conj_ofReal] <;>
      field_simp [hsqrt2_ne] <;>
      simp only [hsqrt2_sq]
  have hPplus_vec : projPlus = Matrix.vecMulVec ketPlus (star ketPlus) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [projPlus, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ketPlus_apply, star_mul', star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal] <;>
      field_simp [hsqrt2_ne] <;>
      simp only [hsqrt2_sq]
  have hPminus_psd : projMinus.PosSemidef := by
    rw [hPminus_vec]; exact Matrix.posSemidef_vecMulVec_self_star ketMinus
  have hPplus_psd : projPlus.PosSemidef := by
    rw [hPplus_vec]; exact Matrix.posSemidef_vecMulVec_self_star ketPlus
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / Real.sqrt p : ℝ) : ℂ) • projMinus + ((1 / Real.sqrt q : ℝ) : ℂ) • projPlus
  have hR_psd : R.PosSemidef :=
    (hPminus_psd.smul (Complex.zero_le_real.mpr (by positivity))).add
      (hPplus_psd.smul (Complex.zero_le_real.mpr (by positivity)))
  obtain ⟨hρ_eq_raw, _⟩ := paramDensity_marginals hp0 hp1
  obtain ⟨hρ_inv_raw, _⟩ := paramDensity_marginals_inv hp0 hp1
  have hρ_eq : ρ = ((1 / 2 : ℂ)) • !![1, ((q - p : ℝ) : ℂ); ((q - p : ℝ) : ℂ), 1] := hρ_eq_raw
  have hρ_inv : ρ⁻¹ = ((1 / (2 * p * q) : ℝ) : ℂ) •
      !![1, ((p - q : ℝ) : ℂ); ((p - q : ℝ) : ℂ), 1] := hρ_inv_raw
  have hq_c : (q : ℂ) = 1 - (p : ℂ) := by simp [q]
  have hρ_unit : IsUnit ρ.det := by
    refine (pmat2_mul_eq_one (B := ρ⁻¹) ?_).1
    rw [hρ_inv, hρ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, ↓reduceIte,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] <;>
      field_simp [hp_ne, hq_ne] <;>
      simp only [hq_c] <;>
      ring
  have hR_sq : R ^ 2 = ρ⁻¹ := by
    rw [sq, hρ_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [R, projMinus, projPlus, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] <;>
      field_simp [hp_ne, hq_ne, hsp_ne, hsq_ne] <;>
      ring_nf <;>
      simp only [hsp_sq, hsq_sq, hq_c] <;>
      ring
  have hsqrt_ρinv : CFC.sqrt ρ⁻¹ = R := by
    have h := CFC.sqrt_sq R (Matrix.nonneg_iff_posSemidef.mpr hR_psd)
    rwa [hR_sq] at h
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have h_eq_Fstar : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      acausalBeliefPropLin (paramDensity p) ρ A =
        Matrix.adjointMap (matrixConditionalYLin (paramDensity p) ρ) (ρ * (R * A * R)) := by
    intro A
    rw [acausalBeliefPropLin_apply, hsqrt_ρinv, Matrix.unitaryChannel_apply, hR_herm,
      adjointMap_matrixConditionalYLin, ← Matrix.mul_assoc ρ⁻¹ ρ (R * A * R),
      Matrix.nonsing_inv_mul _ hρ_unit, one_mul]
  refine ⟨?_, ?_⟩
  · rw [h_eq_Fstar projMinus]
    have hconj : ρ * (R * projMinus * R) = projMinus := by
      rw [hρ_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [R, projMinus, projPlus, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_sub] <;>
        field_simp [hsp_ne, hsq_ne] <;>
        ring_nf <;>
        simp only [hsp_sq, hsq_sq, hq_c] <;>
        ring
    rw [hconj]
    exact param_Fstar_projMinus hp0 hp1
  · rw [h_eq_Fstar projUp]
    set X := ρ * (R * projUp * R)
    set sp_q : ℂ := (Real.sqrt (p / q) : ℂ)
    set sq_p : ℂ := (Real.sqrt (q / p) : ℂ)
    have hX_eq : X =
        ((1 / 4 : ℂ)) • !![
          1 + sp_q + sq_p + 1, -1 + sp_q - sq_p + 1;
          -1 - sp_q + sq_p + 1, 1 - sp_q - sq_p + 1] := by
      have hdiv_pq : sp_q = (Real.sqrt p : ℂ) / (Real.sqrt q : ℂ) := by
        dsimp only [sp_q]; exact_mod_cast Real.sqrt_div hp0.le q
      have hdiv_qp : sq_p = (Real.sqrt q : ℂ) / (Real.sqrt p : ℂ) := by
        dsimp only [sq_p]; exact_mod_cast Real.sqrt_div hq0.le p
      have hsp_cube : (Real.sqrt p : ℂ) ^ 3 = (p : ℂ) * (Real.sqrt p : ℂ) := by
        rw [pow_succ, hsp_sq]
      have hsq_cube : (Real.sqrt q : ℂ) ^ 3 = (q : ℂ) * (Real.sqrt q : ℂ) := by
        rw [pow_succ, hsq_sq]
      dsimp only [X]
      rw [hρ_eq, hdiv_pq, hdiv_qp]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [R, projUp, projMinus, projPlus, Matrix.mul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_sub] <;>
        field_simp [hsp_ne, hsq_ne] <;>
        ring_nf <;>
        simp only [hsp_cube, hsq_cube, hsp_sq, hsq_sq, hq_c] <;>
        ring
    have hprod_sqrt : sp_q * sq_p = 1 := by
      have hr : Real.sqrt (p / q) * Real.sqrt (q / p) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hp0.le hq0.le)]
        have hp_r : p ≠ 0 := hp0.ne'
        have hq_r : q ≠ 0 := hq0.ne'
        rw [show (p / q) * (q / p) = 1 by field_simp [hp_r, hq_r], Real.sqrt_one]
      dsimp only [sp_q, sq_p]; exact_mod_cast hr
    have hprod_sqrt' : sq_p * sp_q = 1 := by
      rw [mul_comm]; exact hprod_sqrt
    have hFstar := (ex4_13_explicit_formulas hp0 hp1 1 X).2.2.2
    have hspq_def : (Real.sqrt (p / (1 - p)) : ℂ) = sp_q := rfl
    have hsqp_def : (Real.sqrt ((1 - p) / p) : ℂ) = sq_p := rfl
    change Matrix.adjointMap (matrixConditionalYLin (paramDensity p) ρ) X = _
    rw [hFstar, hspq_def, hsqp_def, hX_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · ring
    · linear_combination (1 / 2 : ℂ) * hprod_sqrt
    · linear_combination (1 / 2 : ℂ) * hprod_sqrt'
    · ring

end Papers.arxiv_2102_01529
