module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Dhiraj Madan, Debasmita
   Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay, "Optimizing Ansatz
   Design in QAOA for Max-cut", arXiv:2106.02812v4, https://arxiv.org/abs/2106.02812v4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02812.QuantumAnsatz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CNOT Deletion Equivalence (Theorem 1) and Sequential Schedule Validity (Corollary 1.1)

Formalizes Section 3 (`thm:equiv` and `cor:cond`) and the edge-circuit realization identities of
Section 2 of Majumdar, Madan, Bhoumik, Vinayagamurthy, Raghunathan, and Sur-Kolay,
*Optimizing Ansatz Design in QAOA for Max-cut* (`arXiv:2106.02812`).

## Main definitions

- `edgeCircuitU1`, `edgeCircuitU2`, `edgeCircuitU2Rev`: unoptimized 3-gate edge circuit `U₁`,
  first-CNOT-deleted 2-gate circuit `U₂` (matching `main.tex:232`), and second-CNOT-deleted circuit
  (matching the literal product order in `main.tex:206`).
- `EdgeStep`, `circuitTwoQubitCount`, `scheduleCircuit`, `optimizedCount`, `scheduleVertices`,
  `CoversGraph`, `IsCorCondValid`: edge-operator execution schedules and Corollary 1.1 validity.

## Main results

- `edgeCircuitU1_phase_matrix_eq`, `edgeCircuitU1_phase_symm`, `edgeCircuitU1_rz_matrix_eq_smul`:
  exact realization and control/target symmetry of the Max-Cut edge operator.
- `theorem_equiv_general`, `theorem_equiv_phase`, `theorem_equiv_rz`: **Theorem 1 (`thm:equiv`)**.
- `theorem_equiv_literal_order_counterexample`, `theorem_equiv_literal_order_counterexample_rz`:
  counterexamples for the reversed operator-product order in `main.tex:206`.
- `corollary_cond_schedule_eval`, `corollary_cond_qaoa_p1_fidelity_one`,
  `corollary_cond_fresh_either_orientation`, `corollary_cond_visited_must_be_control`:
  **Corollary 1.1 (`cor:cond`)**.
- `circuitTwoQubitCount_scheduleCircuit`, `traditional_qaoa_cnot_count`: exact CNOT gate counts.
-/

public section

namespace Papers.arxiv_2106_02812

open Cslib.Quantum Matrix Finset Complex
open scoped BigOperators

/-! ### Edge operator circuits and Theorem 1 (`thm:equiv`) -/

section EdgeCircuitsAndThm1

variable {n : ℕ}

/-- Unoptimized 3-gate edge circuit `U₁ = [CNOT_{jk}, D_k, CNOT_{jk}]` (Figure 1, `main.tex:160`).
In `Cslib.Quantum.Circuit`, gates are listed in execution order (first applied gate on the left),
so its unitary matrix is `CNOT_{jk} · D_k · CNOT_{jk}`. -/
noncomputable def edgeCircuitU1 {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) : Circuit n :=
  [cnotPlaced hjk, singlePlaced D k, cnotPlaced hjk]

/-- Optimized 2-gate edge circuit `U₂ = [D_k, CNOT_{jk}]` obtained by deleting the *first* CNOT
gate. Its unitary matrix is `CNOT_{jk} · D_k`, matching the proof of Theorem 1
(`main.tex:232`). -/
noncomputable def edgeCircuitU2 {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) : Circuit n :=
  [singlePlaced D k, cnotPlaced hjk]

/-- Circuit `[CNOT_{jk}, D_k]` obtained by deleting the *second* CNOT gate, whose operator product
`D_k · CNOT_{jk}` matches the literal expression printed in the statement of Theorem 1
(`main.tex:206`). Used below to witness that deleting the second CNOT does not preserve the
state. -/
noncomputable def edgeCircuitU2Rev {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) : Circuit n :=
  [cnotPlaced hjk, singlePlaced D k]

/-- Evaluation of `edgeCircuitU1 hjk D` on a state `ψ`. -/
theorem edgeCircuitU1_eval_eq {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) (ψ : Qubits n) :
    (edgeCircuitU1 hjk D).eval ψ =
      (cnotPlaced hjk).eval ((singlePlaced D k).eval ((cnotPlaced hjk).eval ψ)) := by
  simp [edgeCircuitU1, Circuit.eval_cons, Circuit.eval_nil]

/-- Evaluation of `edgeCircuitU2 hjk D` on a state `ψ`. -/
theorem edgeCircuitU2_eval_eq {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) (ψ : Qubits n) :
    (edgeCircuitU2 hjk D).eval ψ =
      (cnotPlaced hjk).eval ((singlePlaced D k).eval ψ) := by
  simp [edgeCircuitU2, Circuit.eval_cons, Circuit.eval_nil]

/-- Every qubit wire of every gate in `edgeCircuitU1 hjk D` belongs to `{j, k}`. -/
theorem edgeCircuitU1_wires_mem {j k : Fin n} (hjk : j ≠ k) (D : Gate 1)
    {g : PlacedGate n} (hg : g ∈ edgeCircuitU1 hjk D) (i : Fin g.arity) :
    g.wires i ∈ s(j, k) := by
  simp only [edgeCircuitU1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · rcases cnotPlaced_wires_mem hjk i with h | h <;> simp [h]
  · rw [singlePlaced_wires_eq]; simp
  · rcases cnotPlaced_wires_mem hjk i with h | h <;> simp [h]

/-- Every qubit wire of every gate in `edgeCircuitU2 hjk D` belongs to `{j, k}`. -/
theorem edgeCircuitU2_wires_mem {j k : Fin n} (hjk : j ≠ k) (D : Gate 1)
    {g : PlacedGate n} (hg : g ∈ edgeCircuitU2 hjk D) (i : Fin g.arity) :
    g.wires i ∈ s(j, k) := by
  simp only [edgeCircuitU2, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rw [singlePlaced_wires_eq]; simp
  · rcases cnotPlaced_wires_mem hjk i with h | h <;> simp [h]

/-- Exact circuit realization: `edgeCircuitU1 hjk (phaseGate (-γ))` has unitary matrix equal to
`exp(-i γ (I - Z_j Z_k) / 2)` (`main.tex:150–170`). -/
theorem edgeCircuitU1_phase_matrix_eq {j k : Fin n} (hjk : j ≠ k) (γ : ℝ) :
    (edgeCircuitU1 hjk (phaseGate (-γ))).matrix = edgeCostUnitary j k γ := by
  apply Subtype.ext
  ext y x
  have heval : ((edgeCircuitU1 hjk (phaseGate (-γ))).eval (ket x)).ofLp y =
      ((edgeCircuitU1 hjk (phaseGate (-γ))).matrix : Matrix _ _ ℂ) y x := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  rw [← heval]
  simp only [edgeCircuitU1, Circuit.eval_cons, Circuit.eval_nil, cnotPlaced_eval_apply]
  rw [← phasePlaced_eq_singlePlaced, phasePlaced_eval_apply, cnotPlaced_eval_apply,
    cnotAction_involutive hjk y, ket_apply, edgeCostUnitary_apply, cnotAction_self,
    Bool.xor_comm (y k) (y j)]
  by_cases hyx : y = x
  · subst hyx
    cases y j ^^ y k <;> simp
  · simp [hyx]

/-- Control/target symmetry of the Max-Cut edge circuit (`main.tex:170`):
swapping control `j` and target `k` yields the identical unitary matrix. -/
theorem edgeCircuitU1_phase_symm {j k : Fin n} (hjk : j ≠ k) (γ : ℝ) :
    (edgeCircuitU1 hjk (phaseGate (-γ))).matrix =
      (edgeCircuitU1 hjk.symm (phaseGate (-γ))).matrix := by
  rw [edgeCircuitU1_phase_matrix_eq, edgeCircuitU1_phase_matrix_eq, edgeCostUnitary_symm]

/-- Action of `edgeCircuitU1 hjk (rzGate θ)` on any basis state `|x⟩`: diagonal with eigenvalue
`e^{i (θ/2) (-1)^{1 - (x_j ⊕ x_k)}}`. -/
theorem edgeCircuitU1_rz_matrix_apply {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) (y x : Fin n → Bool) :
    ((edgeCircuitU1 hjk (rzGate θ)).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (Complex.I * (if (x j ^^ x k) then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  have heval : ((edgeCircuitU1 hjk (rzGate θ)).eval (ket x)).ofLp y =
      ((edgeCircuitU1 hjk (rzGate θ)).matrix : Matrix _ _ ℂ) y x := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  rw [← heval]
  simp only [edgeCircuitU1, Circuit.eval_cons, Circuit.eval_nil, cnotPlaced_eval_apply]
  rw [← rzPlaced_eq_singlePlaced, rzPlaced_eval_apply, cnotPlaced_eval_apply,
    cnotAction_involutive hjk y, ket_apply, cnotAction_self, Bool.xor_comm (y k) (y j)]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- Exact global-phase relation for standard `R_z`:
`edgeCircuitU1 hjk (rzGate (-γ)) = e^{i γ / 2} · exp(-i γ (I - Z_j Z_k) / 2)`. -/
theorem edgeCircuitU1_rz_matrix_eq_smul {j k : Fin n} (hjk : j ≠ k) (γ : ℝ) :
    ((edgeCircuitU1 hjk (rzGate (-γ))).matrix : Matrix _ _ ℂ) =
      Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) •
        (edgeCostUnitary j k γ).1 := by
  ext y x
  rw [edgeCircuitU1_rz_matrix_apply, Matrix.smul_apply, edgeCostUnitary_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    cases y j ^^ y k
    · simp only [↓reduceIte, Bool.false_eq_true, mul_one]
      congr 1; push_cast; ring
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp [hyx]

/-- Control/target symmetry of `edgeCircuitU1` with standard `rzGate`. -/
theorem edgeCircuitU1_rz_symm {j k : Fin n} (hjk : j ≠ k) (θ : ℝ) :
    (edgeCircuitU1 hjk (rzGate θ)).matrix =
      (edgeCircuitU1 hjk.symm (rzGate θ)).matrix := by
  apply Subtype.ext
  ext y x
  simp [edgeCircuitU1_rz_matrix_apply, Bool.xor_comm]

/-- Key invariance lemma: if qubit `k` is outside the phase support `S`, then `CNOT_{jk}` leaves
`phaseSuperposition n S φ` invariant. -/
theorem cnotPlaced_eval_phaseSuperposition {S : Finset (Fin n)} (φ : (S → Bool) → ℝ)
    {j k : Fin n} (hjk : j ≠ k) (hk : k ∉ S) :
    (cnotPlaced hjk).eval (phaseSuperposition n S φ) = phaseSuperposition n S φ := by
  ext y
  rw [cnotPlaced_eval_apply, phaseSuperposition_apply, phaseSuperposition_apply]
  have harg : (fun i : S ↦ cnotAction j k y i.1) = (fun i : S ↦ y i.1) := by
    funext i
    have hik : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
    exact cnotAction_of_ne hik y
  rw [harg]

/-- **Theorem 1 (`thm:equiv`, general single-qubit gate `D`)**:
If `|ψ⟩ = phaseSuperposition n S φ` has relative phase independent of qubit `k` (`k ∉ S`), then
deleting the first applied CNOT gate (`U₂ = CNOT_{jk} (I_j ⊗ D_k)`) produces the exact same state
as `U₁ = CNOT_{jk} (I_j ⊗ D_k) CNOT_{jk}`. -/
theorem theorem_equiv_general {S : Finset (Fin n)} (φ : (S → Bool) → ℝ)
    {j k : Fin n} (hjk : j ≠ k) (hk : k ∉ S) (D : Gate 1) :
    (edgeCircuitU1 hjk D).eval (phaseSuperposition n S φ) =
      (edgeCircuitU2 hjk D).eval (phaseSuperposition n S φ) := by
  simp only [edgeCircuitU1, edgeCircuitU2, Circuit.eval_cons, Circuit.eval_nil]
  rw [cnotPlaced_eval_phaseSuperposition φ hjk hk]

/-- **Theorem 1 (`thm:equiv`, phase-gate convention of Eqs. (4)–(8))**:
For `D = phaseGate (-γ) = exp(-i γ (I - Z)/2)`, `U₁ |ψ⟩ = U₂ |ψ⟩` whenever `k ∉ S`. -/
theorem theorem_equiv_phase {S : Finset (Fin n)} (φ : (S → Bool) → ℝ)
    {j k : Fin n} (hjk : j ≠ k) (hk : k ∉ S) (γ : ℝ) :
    (edgeCircuitU1 hjk (phaseGate (-γ))).eval (phaseSuperposition n S φ) =
      (edgeCircuitU2 hjk (phaseGate (-γ))).eval (phaseSuperposition n S φ) :=
  theorem_equiv_general φ hjk hk (phaseGate (-γ))

/-- **Theorem 1 (`thm:equiv`, standard `R_z(2γ)` convention)**:
For `D = rzGate (2 * γ) = exp(-i γ Z)`, `U₁ |ψ⟩ = U₂ |ψ⟩` whenever `k ∉ S`. -/
theorem theorem_equiv_rz {S : Finset (Fin n)} (φ : (S → Bool) → ℝ)
    {j k : Fin n} (hjk : j ≠ k) (hk : k ∉ S) (γ : ℝ) :
    (edgeCircuitU1 hjk (rzGate (2 * γ))).eval (phaseSuperposition n S φ) =
      (edgeCircuitU2 hjk (rzGate (2 * γ))).eval (phaseSuperposition n S φ) :=
  theorem_equiv_general φ hjk hk (rzGate (2 * γ))

/-- Counterexample for the literal operator-product order `(I_j ⊗ R_z) CNOT_{jk}` printed in
`main.tex:206` (deleting the *second* CNOT gate instead of the *first*): on `n = 2`, `S = ∅`,
`j = 0`, `k = 1`, `γ = π`, `U₁ |ψ₀⟩ ≠ edgeCircuitU2Rev |ψ₀⟩`. -/
theorem theorem_equiv_literal_order_counterexample :
    (edgeCircuitU1 (n := 2) (by decide : (0 : Fin 2) ≠ 1) (phaseGate (-Real.pi))).eval
        (phaseSuperposition 2 ∅ (fun _ ↦ 0)) ≠
      (edgeCircuitU2Rev (n := 2) (by decide : (0 : Fin 2) ≠ 1) (phaseGate (-Real.pi))).eval
        (phaseSuperposition 2 ∅ (fun _ ↦ 0)) := by
  intro heq
  let x : Fin 2 → Bool := fun i ↦ i == 0
  have hpt := congrFun (congrArg WithLp.ofLp heq) x
  have hL : ((edgeCircuitU1 (n := 2) (by decide : (0 : Fin 2) ≠ 1) (phaseGate (-Real.pi))).eval
      (phaseSuperposition 2 ∅ (fun _ ↦ 0))).ofLp x =
      -(((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← uniformState_eq_phaseSuperposition]
    have hmat := edgeCircuitU1_phase_matrix_eq (n := 2) (by decide : (0 : Fin 2) ≠ 1) Real.pi
    simp only [Circuit.eval, hmat, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single x]
    · simp only [edgeCostUnitary_apply, ↓reduceIte, uniformState_apply, x]
      have hx0 : (0 : Fin 2) == 0 := rfl
      have hx1 : ((1 : Fin 2) == 0) = false := rfl
      simp only [hx0, hx1, Bool.xor_false, ↓reduceIte]
      have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [hexp]
      ring
    · intro z _ hzx
      simp [edgeCostUnitary_apply, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ((edgeCircuitU2Rev (n := 2) (by decide : (0 : Fin 2) ≠ 1) (phaseGate (-Real.pi))).eval
      (phaseSuperposition 2 ∅ (fun _ ↦ 0))).ofLp x =
      (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp only [edgeCircuitU2Rev, Circuit.eval_cons, Circuit.eval_nil]
    rw [cnotPlaced_eval_phaseSuperposition (fun _ ↦ 0) (by decide : (0 : Fin 2) ≠ 1) (by simp)]
    rw [← phasePlaced_eq_singlePlaced, phasePlaced_eval_apply]
    have hx1 : x 1 = false := rfl
    simp [hx1, phaseSuperposition_apply]
  rw [hL, hR] at hpt
  have hpos : (0 : ℝ) < (Real.sqrt (2 ^ 2 : ℝ))⁻¹ := by positivity
  have hne : ((((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hzero : (2 : ℂ) * (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) = 0 := by
    linear_combination -hpt
  exact hne ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- Same counterexample to the literal operator-product order in `main.tex:206` under the standard
`rzGate (2 * γ)` convention (`γ = π / 2`). -/
theorem theorem_equiv_literal_order_counterexample_rz :
    (edgeCircuitU1 (n := 2) (by decide : (0 : Fin 2) ≠ 1) (rzGate (2 * (Real.pi / 2)))).eval
        (phaseSuperposition 2 ∅ (fun _ ↦ 0)) ≠
      (edgeCircuitU2Rev (n := 2) (by decide : (0 : Fin 2) ≠ 1) (rzGate (2 * (Real.pi / 2)))).eval
        (phaseSuperposition 2 ∅ (fun _ ↦ 0)) := by
  intro heq
  let x : Fin 2 → Bool := fun i ↦ i == 0
  have hpt := congrFun (congrArg WithLp.ofLp heq) x
  have hL : ((edgeCircuitU1 (n := 2) (by decide : (0 : Fin 2) ≠ 1)
      (rzGate (2 * (Real.pi / 2)))).eval (phaseSuperposition 2 ∅ (fun _ ↦ 0))).ofLp x =
      Complex.I * (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single x]
    · rw [edgeCircuitU1_rz_matrix_apply]
      have hx0 : x 0 = true := rfl
      have hx1 : x 1 = false := rfl
      simp only [↓reduceIte, hx0, hx1, Bool.xor_false, phaseSuperposition_apply,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hexp : Complex.exp (Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [show Complex.I * ((2 * (Real.pi / 2) / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_div_two_mul_I
      rw [hexp]
    · intro z _ hzx
      rw [edgeCircuitU1_rz_matrix_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm hzx)),
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ((edgeCircuitU2Rev (n := 2) (by decide : (0 : Fin 2) ≠ 1)
      (rzGate (2 * (Real.pi / 2)))).eval (phaseSuperposition 2 ∅ (fun _ ↦ 0))).ofLp x =
      -Complex.I * (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp only [edgeCircuitU2Rev, Circuit.eval_cons, Circuit.eval_nil]
    rw [cnotPlaced_eval_phaseSuperposition (fun _ ↦ 0) (by decide : (0 : Fin 2) ≠ 1) (by simp)]
    rw [← rzPlaced_eq_singlePlaced, rzPlaced_eval_apply]
    have hx1 : x 1 = false := rfl
    simp only [hx1, Bool.false_eq_true, ↓reduceIte, phaseSuperposition_apply, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    have hexp : Complex.exp (Complex.I * -((2 * (Real.pi / 2) / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show Complex.I * -((2 * (Real.pi / 2) / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    rw [hexp]
  rw [hL, hR] at hpt
  have hpos : (0 : ℝ) < (Real.sqrt (2 ^ 2 : ℝ))⁻¹ := by positivity
  have hne : ((((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hzero : (2 * Complex.I) * (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) = 0 := by
    linear_combination hpt
  exact hne ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

end EdgeCircuitsAndThm1

/-! ### Edge schedules, CNOT counts, and Corollary 1.1 (`cor:cond`) -/

section SchedulesAndCorCond

variable {n : ℕ}

/-- A single scheduled edge operation in a QAOA Max-Cut circuit: control qubit `ctrl`, target qubit
`targ` (distinct from `ctrl`), and a Boolean flag `opt` indicating whether the first CNOT gate is
deleted (`U₂` if `true`, `U₁` if `false`). -/
@[ext]
structure EdgeStep (n : ℕ) where
  /-- Control qubit of the CNOT gate(s). -/
  ctrl : Fin n
  /-- Target qubit of the CNOT gate(s) and single-qubit rotation. -/
  targ : Fin n
  /-- The two endpoints of an edge are distinct qubits. -/
  ne : ctrl ≠ targ
  /-- `true` if the first CNOT gate is omitted (`U₂`), `false` if both CNOT gates remain (`U₁`). -/
  opt : Bool

/-- Underlying undirected edge `s(ctrl, targ)` of an `EdgeStep`. -/
def EdgeStep.sym2 (s : EdgeStep n) : Sym2 (Fin n) :=
  s(s.ctrl, s.targ)

/-- Characterization of `EdgeStep.sym2`. -/
theorem EdgeStep.sym2_eq (s : EdgeStep n) : s.sym2 = s(s.ctrl, s.targ) := by rfl

/-- The control qubit belongs to `s.sym2`. -/
theorem EdgeStep.ctrl_mem_sym2 (s : EdgeStep n) : s.ctrl ∈ s.sym2 :=
  Sym2.mem_mk_left s.ctrl s.targ

/-- The target qubit belongs to `s.sym2`. -/
theorem EdgeStep.targ_mem_sym2 (s : EdgeStep n) : s.targ ∈ s.sym2 :=
  Sym2.mem_mk_right s.ctrl s.targ

/-- Membership in `s.sym2` characterizes the two endpoints of `s`. -/
theorem EdgeStep.mem_sym2_iff (s : EdgeStep n) (v : Fin n) :
    v ∈ s.sym2 ↔ v = s.ctrl ∨ v = s.targ := by
  rw [s.sym2_eq, Sym2.mem_iff]

/-- Vertices touched by an `EdgeStep`. -/
def EdgeStep.vertices (s : EdgeStep n) : Finset (Fin n) :=
  {s.ctrl, s.targ}

/-- Gate block implementing `s` with single-qubit gate `D`. -/
noncomputable def EdgeStep.circuit (D : Gate 1) (s : EdgeStep n) : Circuit n :=
  if s.opt then edgeCircuitU2 s.ne D else edgeCircuitU1 s.ne D

/-- `EdgeStep.circuit` reduces to `edgeCircuitU2` when `s.opt = true`. -/
theorem EdgeStep.circuit_of_opt_true (D : Gate 1) {s : EdgeStep n} (h : s.opt = true) :
    s.circuit D = edgeCircuitU2 s.ne D := by
  simp [EdgeStep.circuit, h]

/-- `EdgeStep.circuit` reduces to `edgeCircuitU1` when `s.opt = false`. -/
theorem EdgeStep.circuit_of_opt_false (D : Gate 1) {s : EdgeStep n} (h : s.opt = false) :
    s.circuit D = edgeCircuitU1 s.ne D := by
  simp [EdgeStep.circuit, h]

/-- Number of two-qubit (CNOT) gates in a quantum circuit. -/
def circuitTwoQubitCount (C : Circuit n) : ℕ :=
  (C.filter fun g ↦ g.arity == 2).length

@[simp]
theorem circuitTwoQubitCount_nil : circuitTwoQubitCount ([] : Circuit n) = 0 := by rfl

@[simp]
theorem circuitTwoQubitCount_append (C₁ C₂ : Circuit n) :
    circuitTwoQubitCount (C₁ ++ C₂) = circuitTwoQubitCount C₁ + circuitTwoQubitCount C₂ := by
  simp [circuitTwoQubitCount, List.filter_append]

@[simp]
theorem circuitTwoQubitCount_edgeCircuitU1 {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) :
    circuitTwoQubitCount (edgeCircuitU1 hjk D) = 2 := by
  simp [circuitTwoQubitCount, edgeCircuitU1]

@[simp]
theorem circuitTwoQubitCount_edgeCircuitU2 {j k : Fin n} (hjk : j ≠ k) (D : Gate 1) :
    circuitTwoQubitCount (edgeCircuitU2 hjk D) = 1 := by
  simp [circuitTwoQubitCount, edgeCircuitU2]

/-- Circuit assembled from a schedule of edge steps. -/
noncomputable def scheduleCircuit (D : Gate 1) (sched : List (EdgeStep n)) : Circuit n :=
  sched.flatMap (EdgeStep.circuit D)

@[simp]
theorem scheduleCircuit_nil (D : Gate 1) : scheduleCircuit D ([] : List (EdgeStep n)) = [] := by
  rfl

@[simp]
theorem scheduleCircuit_cons (D : Gate 1) (s : EdgeStep n) (sched : List (EdgeStep n)) :
    scheduleCircuit D (s :: sched) = s.circuit D ++ scheduleCircuit D sched := by rfl

@[simp]
theorem scheduleCircuit_append (D : Gate 1) (s₁ s₂ : List (EdgeStep n)) :
    scheduleCircuit D (s₁ ++ s₂) = scheduleCircuit D s₁ ++ scheduleCircuit D s₂ := by
  exact List.flatMap_append

/-- Number of optimized (`opt = true`) steps in a schedule. -/
def optimizedCount (sched : List (EdgeStep n)) : ℕ :=
  (sched.filter fun s ↦ s.opt).length

@[simp]
theorem optimizedCount_nil : optimizedCount ([] : List (EdgeStep n)) = 0 := by rfl

@[simp]
theorem optimizedCount_cons (s : EdgeStep n) (sched : List (EdgeStep n)) :
    optimizedCount (s :: sched) = (if s.opt then 1 else 0) + optimizedCount sched := by
  simp only [optimizedCount, List.filter_cons]
  cases s.opt <;> simp [add_comm]

@[simp]
theorem optimizedCount_append (s₁ s₂ : List (EdgeStep n)) :
    optimizedCount (s₁ ++ s₂) = optimizedCount s₁ + optimizedCount s₂ := by
  simp [optimizedCount, List.filter_append]

/-- If every step in `sched` is optimized, `optimizedCount sched = sched.length`. -/
theorem optimizedCount_eq_length_of_forall_true {sched : List (EdgeStep n)}
    (h : ∀ s ∈ sched, s.opt = true) : optimizedCount sched = sched.length := by
  rw [optimizedCount, List.filter_eq_self.mpr h]

/-- If no step in `sched` is optimized, `optimizedCount sched = 0`. -/
theorem optimizedCount_eq_zero_of_forall_false {sched : List (EdgeStep n)}
    (h : ∀ s ∈ sched, s.opt = false) : optimizedCount sched = 0 := by
  rw [optimizedCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s hs
  simp [h s hs]

/-- `optimizedCount sched` equals the number of indices `i` with `sched[i].opt = true`. -/
theorem optimizedCount_eq_card_fin_filter (sched : List (EdgeStep n)) :
    optimizedCount sched =
      (Finset.univ.filter fun i : Fin sched.length ↦ sched[i].opt = true).card := by
  classical
  have hfn : (fun i : Fin sched.length ↦ sched[i].opt) =
      (fun i : Fin sched.length ↦ decide (sched[i].opt = true)) := by
    funext i
    cases sched[i].opt <;> rfl
  have hlen_map : optimizedCount sched =
      ((List.finRange sched.length).filter fun i ↦ sched[i].opt).length := by
    rw [optimizedCount]
    have hmap : sched = (List.finRange sched.length).map fun i ↦ sched[i] := by
      rw [← List.ofFn_eq_map]
      exact List.ofFn_getElem.symm
    conv_lhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hlen_map, hfn, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp

/-- The number of optimized steps is at most the schedule length. -/
theorem optimizedCount_le_length (sched : List (EdgeStep n)) :
    optimizedCount sched ≤ sched.length :=
  List.length_filter_le _ _

/-- Exact CNOT-gate count of `scheduleCircuit D sched`: `2 * sched.length - optimizedCount sched`
(every unoptimized edge uses `2` CNOTs and every optimized edge uses `1` CNOT). -/
theorem circuitTwoQubitCount_scheduleCircuit (D : Gate 1) (sched : List (EdgeStep n)) :
    circuitTwoQubitCount (scheduleCircuit D sched) + optimizedCount sched = 2 * sched.length := by
  induction sched with
  | nil => simp [optimizedCount]
  | cons s sched ih =>
    simp only [scheduleCircuit_cons, circuitTwoQubitCount_append, optimizedCount,
      List.filter_cons, List.length_cons]
    cases hs : s.opt
    · simp only [EdgeStep.circuit, hs, Bool.false_eq_true, ↓reduceIte,
        circuitTwoQubitCount_edgeCircuitU1]
      simp only [optimizedCount] at ih
      omega
    · simp only [EdgeStep.circuit, hs, ↓reduceIte, circuitTwoQubitCount_edgeCircuitU2,
        List.length_cons]
      simp only [optimizedCount] at ih
      omega

/-- Exact CNOT count in subtraction form: `2 * m - #opt`. -/
theorem circuitTwoQubitCount_scheduleCircuit_eq (D : Gate 1) (sched : List (EdgeStep n)) :
    circuitTwoQubitCount (scheduleCircuit D sched) = 2 * sched.length - optimizedCount sched := by
  have h := circuitTwoQubitCount_scheduleCircuit D sched
  omega

/-- Traditional unoptimized depth-`p` QAOA for a graph with `m` edges uses `2 * m * p` CNOT gates
(abstract and Section 1 of `arXiv:2106.02812`). -/
theorem traditional_qaoa_cnot_count (D : Gate 1) (sched : List (EdgeStep n)) (p : ℕ)
    (hunopt : ∀ s ∈ sched, s.opt = false) :
    circuitTwoQubitCount ((List.replicate p (scheduleCircuit D sched)).flatten) =
      2 * sched.length * p := by
  have hopt : optimizedCount sched = 0 := by
    simp only [optimizedCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro s hs
    simp [hunopt s hs]
  have h1 : circuitTwoQubitCount (scheduleCircuit D sched) = 2 * sched.length := by
    have h := circuitTwoQubitCount_scheduleCircuit D sched
    omega
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, circuitTwoQubitCount_append, h1, ih]
    ring

/-- The set of all vertices occurring in a list of edge steps. -/
def scheduleVertices (sched : List (EdgeStep n)) : Finset (Fin n) :=
  sched.foldl (fun acc s ↦ acc ∪ s.vertices) ∅

private theorem mem_foldl_union {α β : Type*} [DecidableEq α] (f : β → Finset α) :
    ∀ (L : List β) (acc : Finset α) (x : α),
      x ∈ L.foldl (fun s b ↦ s ∪ f b) acc ↔ x ∈ acc ∨ ∃ b ∈ L, x ∈ f b
  | [], acc, x => by simp
  | b :: L, acc, x => by
    simp only [List.foldl_cons, mem_foldl_union f L, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((hacc | hb) | ⟨c, hcL, hxc⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨b, Or.inl rfl, hb⟩
      · exact Or.inr ⟨c, Or.inr hcL, hxc⟩
    · rintro (hacc | ⟨c, rfl | hcL, hxc⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hxc)
      · exact Or.inr ⟨c, hcL, hxc⟩

/-- A vertex belongs to `scheduleVertices sched` iff it is an endpoint of some step in `sched`. -/
theorem mem_scheduleVertices_iff (sched : List (EdgeStep n)) (v : Fin n) :
    v ∈ scheduleVertices sched ↔ ∃ s ∈ sched, v = s.ctrl ∨ v = s.targ := by
  rw [scheduleVertices, mem_foldl_union]
  simp [EdgeStep.vertices]

/-- **Corollary 1.1 (`cor:cond`) validity predicate**:
A schedule satisfies Corollary 1.1 if whenever a step at index `i` is marked optimized
(`opt = true`), its target qubit `targ` does not appear as an endpoint (`ctrl` or `targ`) of any
earlier step `j < i`. -/
def IsCorCondValid (sched : List (EdgeStep n)) : Prop :=
  ∀ (i : ℕ) (hi : i < sched.length), sched[i].opt = true →
    ∀ (j : ℕ) (hj : j < i),
      sched[i].targ ≠ sched[j].ctrl ∧ sched[i].targ ≠ sched[j].targ

/-- Characterization of `IsCorCondValid`. -/
theorem isCorCondValid_iff (sched : List (EdgeStep n)) :
    IsCorCondValid sched ↔
      ∀ (i : ℕ) (hi : i < sched.length), sched[i].opt = true →
        ∀ (j : ℕ) (hj : j < i),
          sched[i].targ ≠ sched[j].ctrl ∧ sched[i].targ ≠ sched[j].targ := by
  rfl

/-- Empty schedule satisfies Corollary 1.1. -/
theorem isCorCondValid_nil : IsCorCondValid ([] : List (EdgeStep n)) := by
  intro i hi
  simp at hi

/-- Extending a Corollary 1.1-valid schedule by one step preserves validity iff either the new step
is unoptimized or its target has not appeared in the prefix. -/
theorem isCorCondValid_append_singleton {sched : List (EdgeStep n)} {s : EdgeStep n} :
    IsCorCondValid (sched ++ [s]) ↔
      IsCorCondValid sched ∧ (s.opt = true → s.targ ∉ scheduleVertices sched) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hopt j hj
      have hi' : i < (sched ++ [s]).length := by simp; omega
      have h' := h i hi' (by simpa [List.getElem_append_left hi] using hopt) j hj
      simpa [List.getElem_append_left hi, List.getElem_append_left (hj.trans hi)] using h'
    · intro hopt hmem
      rw [mem_scheduleVertices_iff] at hmem
      obtain ⟨t, ht, hvt⟩ := hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      have hi : sched.length < (sched ++ [s]).length := by simp
      have h' := h sched.length hi (by simpa using hopt) j hj
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left hj] at h'
      rcases hvt with h1 | h2
      · exact h'.1 h1
      · exact h'.2 h2
  · rintro ⟨hsched, hfresh⟩ i hi hopt j hj
    by_cases hilt : i < sched.length
    · have hjlt : j < sched.length := hj.trans hilt
      simpa [List.getElem_append_left hilt, List.getElem_append_left hjlt] using
        hsched i hilt (by simpa [List.getElem_append_left hilt] using hopt) j hj
    · have hieq : i = sched.length := by simp at hi; omega
      subst hieq
      have hjlt : j < sched.length := hj
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hopt ⊢
      simp only [List.getElem_append_left hjlt]
      have hnot := hfresh hopt
      rw [mem_scheduleVertices_iff] at hnot
      refine ⟨fun h ↦ hnot ⟨sched[j], List.getElem_mem hjlt, Or.inl h⟩,
        fun h ↦ hnot ⟨sched[j], List.getElem_mem hjlt, Or.inr h⟩⟩

/-- Appending unoptimized steps to any Corollary 1.1-valid schedule preserves validity. -/
theorem isCorCondValid_append_unoptimized {s₁ s₂ : List (EdgeStep n)}
    (h₁ : IsCorCondValid s₁) (h₂ : ∀ s ∈ s₂, s.opt = false) :
    IsCorCondValid (s₁ ++ s₂) := by
  induction s₂ using List.reverseRecOn with
  | nil => simpa using h₁
  | append_singleton s₂ a ih =>
    rw [← List.append_assoc, isCorCondValid_append_singleton]
    refine ⟨ih (fun s hs ↦ h₂ s (List.mem_append_left _ hs)), fun hopt ↦ ?_⟩
    have hfalse := h₂ a (by simp)
    rw [hfalse] at hopt
    exact absurd hopt (by decide)

/-- A schedule covers a simple graph `G` when its undirected edges have no duplicates and equal
`G.edgeSet`. -/
def CoversGraph (G : SimpleGraph (Fin n)) (sched : List (EdgeStep n)) : Prop :=
  (sched.map EdgeStep.sym2).Nodup ∧ ∀ e : Sym2 (Fin n), e ∈ G.edgeSet ↔ e ∈ sched.map EdgeStep.sym2

/-- Characterization of `CoversGraph`. -/
theorem coversGraph_iff (G : SimpleGraph (Fin n)) (sched : List (EdgeStep n)) :
    CoversGraph G sched ↔
      (sched.map EdgeStep.sym2).Nodup ∧
        ∀ e : Sym2 (Fin n), e ∈ G.edgeSet ↔ e ∈ sched.map EdgeStep.sym2 := by
  rfl

/-- Cumulative phase function `φ(x) = -γ ∑_{s ∈ sched} (x_{s.ctrl} ⊕ x_{s.targ})` restricted to
`scheduleVertices sched`. -/
def schedulePhase (γ : ℝ) (sched : List (EdgeStep n)) (x : scheduleVertices sched → Bool) : ℝ :=
  -γ * (sched.attach.map fun ⟨s, hs⟩ ↦
    let bc := x ⟨s.ctrl, (mem_scheduleVertices_iff sched s.ctrl).mpr ⟨s, hs, Or.inl rfl⟩⟩
    let bt := x ⟨s.targ, (mem_scheduleVertices_iff sched s.targ).mpr ⟨s, hs, Or.inr rfl⟩⟩
    if bc ^^ bt then (1 : ℝ) else 0).sum

/-- Evaluation lemma for `schedulePhase` on the restriction of a full bitstring `x`. -/
theorem schedulePhase_eq (γ : ℝ) (sched : List (EdgeStep n)) (x : Fin n → Bool) :
    schedulePhase γ sched (fun i ↦ x i.1) =
      -γ * (sched.map fun s ↦ if x s.ctrl ^^ x s.targ then (1 : ℝ) else 0).sum := by
  simp only [schedulePhase]
  congr 2
  induction sched with
  | nil => rfl
  | cons a L ihL =>
    rw [List.attach_cons, List.map_cons, List.map_map, List.map_cons]
    exact congrArg _ ihL

/-- Evaluating a single unoptimized edge `U₁(j, k)` on a `phaseSuperposition` adds
`-γ (x_j ⊕ x_k)` to the phase, extending the phase support from `S` to `S ∪ {j, k}`. -/
private theorem edgeCircuitU1_phase_eval_phaseSuperposition {S : Finset (Fin n)}
    (φ : (S → Bool) → ℝ) {j k : Fin n} (hjk : j ≠ k) (γ : ℝ) :
    (edgeCircuitU1 hjk (phaseGate (-γ))).eval (phaseSuperposition n S φ) =
      phaseSuperposition n (S ∪ {j, k}) (fun x ↦
        φ (fun i ↦ x ⟨i.1, Finset.mem_union_left _ i.2⟩) +
        (-γ) * (if (x ⟨j, Finset.mem_union_right _ (by simp)⟩ ^^
                    x ⟨k, Finset.mem_union_right _ (by simp)⟩)
                then (1 : ℝ) else 0)) := by
  ext y
  have hmat := edgeCircuitU1_phase_matrix_eq hjk γ
  simp only [Circuit.eval, hmat, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · simp only [edgeCostUnitary_apply, ↓reduceIte, phaseSuperposition_apply]
    cases hy : y j ^^ y k
    · simp
    · simp only [↓reduceIte, mul_one, Complex.ofReal_add, Complex.ofReal_neg, mul_add,
        Complex.exp_add]
      rw [show -Complex.I * (γ : ℂ) = Complex.I * -(γ : ℂ) by ring]
      ring
  · intro z _ hzy
    simp [edgeCostUnitary_apply, Ne.symm hzy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive phase invariant for any `IsCorCondValid` schedule: executing `scheduleCircuit` on
`uniformState n` produces the exact same `phaseSuperposition` on `scheduleVertices sched` as the
product of exact edge cost unitaries `∏_{s ∈ sched} exp(-i γ (I - Z_{s.ctrl} Z_{s.targ})/2)`. -/
theorem scheduleCircuit_phase_eval_of_isCorCondValid (γ : ℝ) :
    ∀ (sched : List (EdgeStep n)), IsCorCondValid sched →
      (scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n) =
        phaseSuperposition n (scheduleVertices sched) (schedulePhase γ sched) ∧
      (scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n) =
        unitaryEquiv ((sched.map fun s ↦ sym2EdgeCostUnitary s.sym2 γ).prod) (uniformState n) := by
  intro sched
  induction sched using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨?_, ?_⟩
    · ext y
      simp [uniformState_apply, phaseSuperposition_apply, schedulePhase]
    · simp
  | append_singleton sched s ih =>
    intro hval
    obtain ⟨hprev, hfresh⟩ := isCorCondValid_append_singleton.mp hval
    obtain ⟨hsup, hprod⟩ := ih hprev
    have hstep_eq : (s.circuit (phaseGate (-γ))).eval
        (phaseSuperposition n (scheduleVertices sched) (schedulePhase γ sched)) =
        (edgeCircuitU1 s.ne (phaseGate (-γ))).eval
          (phaseSuperposition n (scheduleVertices sched) (schedulePhase γ sched)) := by
      cases hs : s.opt
      · simp [EdgeStep.circuit, hs]
      · simp only [EdgeStep.circuit, hs, ↓reduceIte]
        exact (theorem_equiv_phase (schedulePhase γ sched) s.ne (hfresh hs) γ).symm
    have heval : (scheduleCircuit (phaseGate (-γ)) (sched ++ [s])).eval (uniformState n) =
        (edgeCircuitU1 s.ne (phaseGate (-γ))).eval
          (phaseSuperposition n (scheduleVertices sched) (schedulePhase γ sched)) := by
      rw [scheduleCircuit_append, Circuit.eval_append, hsup]
      simp only [scheduleCircuit_cons, scheduleCircuit_nil, List.append_nil]
      exact hstep_eq
    refine ⟨?_, ?_⟩
    · rw [heval, edgeCircuitU1_phase_eval_phaseSuperposition]
      ext y
      simp only [phaseSuperposition_apply]
      congr 2
      have hphase : schedulePhase γ sched (fun i ↦ y i.1) +
          (-γ) * (if y s.ctrl ^^ y s.targ then (1 : ℝ) else 0) =
          schedulePhase γ (sched ++ [s]) (fun i ↦ y i.1) := by
        simp only [schedulePhase]
        have hsum_app : ((sched ++ [s]).attach.map fun x ↦
            if y x.1.ctrl ^^ y x.1.targ then (1 : ℝ) else 0).sum =
            (sched.attach.map fun x ↦ if y x.1.ctrl ^^ y x.1.targ then (1 : ℝ) else 0).sum +
            (if y s.ctrl ^^ y s.targ then (1 : ℝ) else 0) := by
          have h1 : ∀ (L : List (EdgeStep n)),
              (L.attach.map fun x ↦ if y x.1.ctrl ^^ y x.1.targ then (1 : ℝ) else 0) =
              L.map fun x ↦ if y x.ctrl ^^ y x.targ then (1 : ℝ) else 0 := by
            intro L
            induction L with
            | nil => rfl
            | cons a L ihL =>
              rw [List.attach_cons, List.map_cons, List.map_map, List.map_cons]
              exact congrArg _ ihL
          rw [h1 (sched ++ [s]), h1 sched, List.map_append, List.sum_append]
          simp
        rw [hsum_app]
        ring
      rw [hphase]
    · rw [heval, ← hsup, hprod]
      have hmat := edgeCircuitU1_phase_matrix_eq s.ne γ
      have hcomm : sym2EdgeCostUnitary s.sym2 γ *
          (sched.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod =
          (sched.map fun t ↦ sym2EdgeCostUnitary t.sym2 γ).prod *
            sym2EdgeCostUnitary s.sym2 γ := by
        clear ih hval hprev hfresh hsup hprod hstep_eq heval hmat
        induction sched with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.prod_cons]
          rw [← mul_assoc, sym2EdgeCostUnitary_comm, mul_assoc, iht, ← mul_assoc]
      simp only [Circuit.eval, hmat, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, ← unitaryEquiv_mul]
      rw [← sym2EdgeCostUnitary_mk s.ctrl s.targ γ]
      exact congrArg (fun U ↦ unitaryEquiv U (uniformState n)) hcomm

/-- **Corollary 1.1 (`cor:cond`)**: Any `IsCorCondValid` schedule covering `G` implements the exact
Max-Cut cost unitary `exp(-i γ H_P)` on `|ψ₀⟩`, matching the unoptimized QAOA cost circuit
identically for all `γ ∈ ℝ`. -/
theorem corollary_cond_schedule_eval (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : ℝ)
    {sched : List (EdgeStep n)} (hcov : CoversGraph G sched) (hval : IsCorCondValid sched) :
    (scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n) =
      unitaryEquiv (unweightedCostUnitary G γ) (uniformState n) := by
  rw [(scheduleCircuit_phase_eval_of_isCorCondValid γ sched hval).2]
  have hfac := unweightedCostUnitary_eq_list_prod G γ hcov.1 hcov.2
  rw [hfac, List.map_map]
  rfl

/-- **Corollary 1.1 (`cor:cond`, full `p = 1` QAOA fidelity)**:
Replacing the cost circuit in `p = 1` QAOA by any `IsCorCondValid` schedule covering `G` produces
the exact same state as `qaoaAnsatz G 1` and achieves fidelity `1` for all `γ, β ∈ ℝ`. -/
theorem corollary_cond_qaoa_p1_fidelity_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ β : ℝ) {sched : List (EdgeStep n)} (hcov : CoversGraph G sched)
    (hval : IsCorCondValid sched) :
    (mixerCircuit n β).eval ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
      qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) ∧
    stateFidelity (qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β))
      ((mixerCircuit n β).eval ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n))) =
      1 := by
  have heq : (mixerCircuit n β).eval
      ((scheduleCircuit (phaseGate (-γ)) sched).eval (uniformState n)) =
      qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) := by
    rw [corollary_cond_schedule_eval G γ hcov hval, qaoaAnsatz_one]
  exact ⟨heq, by rw [heq]; exact stateFidelity_self_of_norm_eq_one (norm_qaoaAnsatz G 1 _ _)⟩

/-- Clause (1) of Corollary 1.1 (`cor:cond`): when both endpoints of an edge `(j, k)` are operated
on for the first time (`j, k ∉ scheduleVertices sched`), either `j` or `k` may act as target while
preserving Corollary 1.1 validity. -/
theorem corollary_cond_fresh_either_orientation {sched : List (EdgeStep n)}
    (hval : IsCorCondValid sched) {j k : Fin n} (hjk : j ≠ k)
    (hj : j ∉ scheduleVertices sched) (hk : k ∉ scheduleVertices sched) :
    IsCorCondValid (sched ++ [⟨j, k, hjk, true⟩]) ∧
    IsCorCondValid (sched ++ [⟨k, j, hjk.symm, true⟩]) :=
  ⟨isCorCondValid_append_singleton.mpr ⟨hval, fun _ ↦ hk⟩,
   isCorCondValid_append_singleton.mpr ⟨hval, fun _ ↦ hj⟩⟩

/-- Clause (2) of Corollary 1.1 (`cor:cond`): if `j` has already occurred in an earlier edge
operator, then an optimized step with `j` as target violates `IsCorCondValid`, whereas `j` may act
as control whenever the other endpoint `k` is fresh. -/
theorem corollary_cond_visited_must_be_control {sched : List (EdgeStep n)}
    (hval : IsCorCondValid sched) {j k : Fin n} (hjk : j ≠ k)
    (hj : j ∈ scheduleVertices sched) (hk : k ∉ scheduleVertices sched) :
    ¬ IsCorCondValid (sched ++ [⟨k, j, hjk.symm, true⟩]) ∧
    IsCorCondValid (sched ++ [⟨j, k, hjk, true⟩]) :=
  ⟨fun h ↦ (isCorCondValid_append_singleton.mp h).2 rfl hj,
   isCorCondValid_append_singleton.mpr ⟨hval, fun _ ↦ hk⟩⟩

end SchedulesAndCorCond

end Papers.arxiv_2106_02812
