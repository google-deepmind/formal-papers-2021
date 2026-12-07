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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QAOA Max-Cut Quantum Gates, Hamiltonians, and Ansatz States

Formalizes the quantum gate primitives, Max-Cut problem and mixer Hamiltonians, uniform and
phase-supported superposition states, and depth-`p` QAOA ansatz from Sections 1–2 and Eq. (16) of
Majumdar, Madan, Bhoumik, Vinayagamurthy, Raghunathan, and Sur-Kolay, *Optimizing Ansatz Design in
QAOA for Max-cut* (`arXiv:2106.02812`), built directly on `Cslib.Quantum`
(`CslibFrontier.Computability.Circuit.Quantum.Basic`).

## Main definitions

- `phaseGate`, `rzGate`, `rxGate`: single-qubit phase, `R_z`, and `R_x` rotation gates.
- `cnotPlaced`, `phasePlaced`, `rzPlaced`, `rxPlaced`, `hadamardPlaced`: placed register gates.
- `uniformState`, `phaseSuperposition`, `hadamardLayer`, `stateFidelity`: uniform superposition
  `|ψ₀⟩`, phase superpositions supported on `S ⊆ Fin n`, Hadamard preparation layer, and fidelity
  `|⟨ψ | ψ_e⟩|²` (Eq. (16)).
- `problemHamiltonian`, `mixerHamiltonian`, `edgeCostUnitary`, `costUnitary`,
  `unweightedCostUnitary`, `mixerCircuit`, `qaoaLayer`, `qaoaAnsatz`: Max-Cut QAOA Hamiltonians
  (Eq. (2), using the updated `+(1/2)` sign of `main.tex:84–88` rather than `-(1/2)` of
  `arXiv:2106.02812v4`; equivalent up to `γ ↦ -γ`) and depth-`p` ansatz (Eq. (1)).

## Main results

- `placedGate_matrix_comm_of_disjoint`, `circuit_matrix_comm_of_disjoint`: gates and circuits on
  disjoint qubit sets commute.
- `hadamardLayer_eval_ket_zero`: `H^{⊗ n} |0ⁿ⟩ = |ψ₀⟩`.
- `problemHamiltonian_apply`: `H_P` is diagonal with Max-Cut eigenvalues.
- `unweightedCostUnitary_eq_list_prod`: `exp(-i γ H_P) = ∏_{e ∈ E} exp(-i γ (I - Z_e) / 2)`.
-/

public section

namespace Papers.arxiv_2106_02812

open Cslib.Quantum Matrix Finset Complex
open scoped BigOperators InnerProductSpace

/-! ### Single-qubit phase and rotation gates -/

section SingleQubitGates

/-- Single-qubit phase gate `diag(1, e^{i φ})`. Setting `φ = -γ` yields `exp(-i γ (I - Z)/2)`,
whose action `|x⟩ ↦ e^{-i γ x} |x⟩` matches Eqs. (4)–(8) of `arXiv:2106.02812`. -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * φ) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * φ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * φ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * φ) else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * φ) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * φ) else 1) else 0) *
            star (if x 0 = b then (if b then Complex.exp (Complex.I * φ) else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

/-- Matrix entries of `phaseGate φ`. -/
theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * φ) else 1) else 0 := by
  rfl

/-- Standard single-qubit Pauli-`Z` rotation gate
`R_z(θ) = exp(-i (θ / 2) Z) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        Complex.exp (Complex.I * (if x 0 then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
      else 0, by
    have hunit (r : ℝ) : Complex.exp (Complex.I * (r : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then
          Complex.exp (Complex.I * (if z 0 then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
        else 0) *
          star (if x 0 = z 0 then
            Complex.exp (Complex.I * (if z 0 then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
          else 0)) =
        ∑ b : Bool,
          (if y 0 = b then
            Complex.exp (Complex.I * (if b then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
          else 0) *
            star (if x 0 = b then
              Complex.exp (Complex.I * (if b then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
            else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0
    · simpa [Complex.ofReal_neg] using hunit (-(θ / 2))
    · simp
    · simp
    · simpa using hunit (θ / 2)⟩

/-- Matrix entries of `rzGate θ`. -/
theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        Complex.exp (Complex.I * (if x 0 then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ)))
      else 0 := by
  rfl

/-- Exact global-phase relation between `rzGate (-γ)` and `phaseGate (-γ)`:
`R_z(-γ) = e^{i γ / 2} · diag(1, e^{-i γ})`. -/
theorem rzGate_neg_eq_smul_phaseGate (γ : ℝ) :
    (rzGate (-γ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) •
        (phaseGate (-γ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [rzGate_apply, Matrix.smul_apply, phaseGate_apply, smul_eq_mul]
  by_cases hyx : y 0 = x 0
  · cases hx : x 0
    · simp only [hyx, hx, ↓reduceIte, Bool.false_eq_true, mul_one]
      congr 1
      push_cast
      ring
    · simp only [hyx, hx, ↓reduceIte, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  · simp [hyx]

/-- Standard single-qubit Pauli-`X` rotation gate
`R_x(θ) = exp(-i (θ / 2) X) = cos(θ / 2) I - i sin(θ / 2) X`. -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ), by
    have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
        ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
      exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = z 0 then (Real.cos (θ / 2) : ℂ)
            else -Complex.I * (Real.sin (θ / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
            star (if x 0 = b then (Real.cos (θ / 2) : ℂ)
              else -Complex.I * (Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0
    · simp only [↓reduceIte, Bool.false_eq_true, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      linear_combination hcs - (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) * hI
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def, map_mul,
        map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def, map_mul,
        map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    · simp only [↓reduceIte, Bool.true_eq_false, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      linear_combination hcs - (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) * hI⟩

/-- Matrix entries of `rxGate θ`. -/
theorem rxGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

end SingleQubitGates

/-! ### Wire embeddings, placed gates, and disjoint-wire commutativity -/

section PlacedGates

variable {n : ℕ}

/-- Single-wire embedding placing wire `0` at qubit `k`. -/
def wire1 (k : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp]
theorem wire1_apply (k : Fin n) (i : Fin 1) : wire1 k i = k := by rfl

/-- Two-wire embedding placing wire `0` (control) at `j` and wire `1` (target) at `k`. -/
def wire2 {j k : Fin n} (hjk : j ≠ k) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then j else k, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hjk
    · exact absurd hab hjk.symm
    · rfl⟩

@[simp]
theorem wire2_zero {j k : Fin n} (hjk : j ≠ k) : wire2 hjk 0 = j := by rfl

@[simp]
theorem wire2_one {j k : Fin n} (hjk : j ≠ k) : wire2 hjk 1 = k := by rfl

/-- Place a single-qubit gate `G` on qubit `k`. -/
def singlePlaced (G : Gate 1) (k : Fin n) : PlacedGate n :=
  ⟨1, G, wire1 k⟩

/-- Place `CNOT` with control qubit `j` and target qubit `k`. -/
noncomputable def cnotPlaced {j k : Fin n} (hjk : j ≠ k) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 hjk⟩

/-- Place `phaseGate φ` on qubit `k`. -/
noncomputable def phasePlaced (φ : ℝ) (k : Fin n) : PlacedGate n :=
  singlePlaced (phaseGate φ) k

/-- Place `rzGate θ` on qubit `k`. -/
noncomputable def rzPlaced (θ : ℝ) (k : Fin n) : PlacedGate n :=
  singlePlaced (rzGate θ) k

/-- Place `rxGate θ` on qubit `k`. -/
noncomputable def rxPlaced (θ : ℝ) (k : Fin n) : PlacedGate n :=
  singlePlaced (rxGate θ) k

/-- Place `Gate.hadamard` on qubit `k`. -/
noncomputable def hadamardPlaced (k : Fin n) : PlacedGate n :=
  singlePlaced Gate.hadamard k

@[simp]
theorem singlePlaced_arity (G : Gate 1) (k : Fin n) : (singlePlaced G k).arity = 1 := by rfl

@[simp]
theorem cnotPlaced_arity {j k : Fin n} (hjk : j ≠ k) : (cnotPlaced hjk).arity = 2 := by rfl

/-- Every wire of `singlePlaced G k` is qubit `k`. -/
theorem singlePlaced_wires_eq (G : Gate 1) (k : Fin n) (i : Fin (singlePlaced G k).arity) :
    (singlePlaced G k).wires i = k := by
  rfl

/-- Every wire of `cnotPlaced hjk` is either the control `j` or the target `k`. -/
theorem cnotPlaced_wires_mem {j k : Fin n} (hjk : j ≠ k) (i : Fin (cnotPlaced hjk).arity) :
    (cnotPlaced hjk).wires i = j ∨ (cnotPlaced hjk).wires i = k := by
  change (wire2 hjk) i = j ∨ (wire2 hjk) i = k
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Basis involution induced by `CNOT_{jk}`: flips target bit `k` when control bit `j` is `true`. -/
def cnotAction (j k : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x k (x k ^^ x j)

/-- `cnotAction j k` updates target qubit `k` to `x k ^^ x j`. -/
@[simp]
theorem cnotAction_self (j k : Fin n) (x : Fin n → Bool) :
    cnotAction j k x k = (x k ^^ x j) := by
  simp [cnotAction]

/-- `cnotAction j k` leaves every qubit `i ≠ k` unchanged. -/
theorem cnotAction_of_ne {j k i : Fin n} (hik : i ≠ k) (x : Fin n → Bool) :
    cnotAction j k x i = x i := by
  simp [cnotAction, hik]

/-- `phasePlaced φ k` is `singlePlaced (phaseGate φ) k`. -/
theorem phasePlaced_eq_singlePlaced (φ : ℝ) (k : Fin n) :
    phasePlaced φ k = singlePlaced (phaseGate φ) k := by
  rfl

/-- `rzPlaced θ k` is `singlePlaced (rzGate θ) k`. -/
theorem rzPlaced_eq_singlePlaced (θ : ℝ) (k : Fin n) :
    rzPlaced θ k = singlePlaced (rzGate θ) k := by
  rfl

/-- `cnotAction j k` is an involution whenever `j ≠ k`. -/
theorem cnotAction_involutive {j k : Fin n} (hjk : j ≠ k) :
    Function.Involutive (cnotAction j k) := by
  intro x
  funext i
  by_cases hik : i = k
  · subst hik
    simp [cnotAction, hjk]
  · simp [cnotAction, hik]

/-- `cnotPlaced hjk` maps computational basis state `|x⟩` to `|cnotAction j k x⟩`. -/
theorem cnotPlaced_eval_ket {j k : Fin n} (hjk : j ≠ k) (x : Fin n → Bool) :
    (cnotPlaced hjk).eval (ket x) = ket (cnotAction j k x) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ m, (¬∃ i : Fin 2, wire2 hjk i = m) → y m = x m then
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ wire2 hjk) (x ∘ wire2 hjk)
    else 0) = if y = cnotAction j k x then 1 else 0
  rw [Gate.cnot_apply]
  have hcond : (∀ m, (¬∃ i : Fin 2, wire2 hjk i = m) → y m = x m) ∧
      y ∘ wire2 hjk = Function.update (x ∘ wire2 hjk) 1 ((x ∘ wire2 hjk) 1 ^^ (x ∘ wire2 hjk) 0) ↔
      y = cnotAction j k x := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext m
      by_cases hmk : m = k
      · subst hmk
        have h1 := congrFun hon 1
        simp only [Function.comp_apply, wire2_one, wire2_zero, Function.update_self] at h1
        simpa [cnotAction] using h1
      · by_cases hmj : m = j
        · subst hmj
          have h0 := congrFun hon 0
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp only [Function.comp_apply, wire2_zero, Function.update_of_ne h01] at h0
          simpa [cnotAction, hmk] using h0
        · rw [cnotAction, Function.update_of_ne hmk]
          apply hoff m
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hmj hi.symm
          · exact hmk hi.symm
    · rintro rfl
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · have hmk : m ≠ k := fun h ↦ hm ⟨1, h.symm⟩
        simp [cnotAction, hmk]
      · funext i
        fin_cases i
        · simp [cnotAction, hjk]
        · simp [cnotAction]
  by_cases h : y = cnotAction j k x
  · obtain ⟨h1, h2⟩ := hcond.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    by_cases h1 : ∀ m, (¬∃ i : Fin 2, wire2 hjk i = m) → y m = x m
    · have h2 : y ∘ wire2 hjk ≠
          Function.update (x ∘ wire2 hjk) 1 ((x ∘ wire2 hjk) 1 ^^ (x ∘ wire2 hjk) 0) :=
        fun h2 ↦ h (hcond.mp ⟨h1, h2⟩)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]

/-- Coordinatewise action of `cnotPlaced hjk` on any `n`-qubit state `ψ`. -/
@[simp]
theorem cnotPlaced_eval_apply {j k : Fin n} (hjk : j ≠ k) (ψ : Qubits n) (y : Fin n → Bool) :
    ((cnotPlaced hjk).eval ψ).ofLp y = ψ.ofLp (cnotAction j k y) :=
  PlacedGate.eval_apply_of_involutive (cnotPlaced hjk) (cnotAction_involutive hjk)
    (cnotPlaced_eval_ket hjk) ψ y

/-- `CNOT_{jk}` is its own inverse on states. -/
@[simp]
theorem cnotPlaced_eval_self {j k : Fin n} (hjk : j ≠ k) (ψ : Qubits n) :
    (cnotPlaced hjk).eval ((cnotPlaced hjk).eval ψ) = ψ := by
  ext y
  simp [cnotAction_involutive hjk y]

/-- `CNOT_{jk}` squares to the identity unitary. -/
@[simp]
theorem cnotPlaced_matrix_mul_self {j k : Fin n} (hjk : j ≠ k) :
    (cnotPlaced hjk).matrix * (cnotPlaced hjk).matrix = 1 := by
  apply Subtype.ext
  ext y x
  have h1 : (unitaryEquiv ((cnotPlaced hjk).matrix * (cnotPlaced hjk).matrix) (ket x)).ofLp y =
      ((cnotPlaced hjk).matrix * (cnotPlaced hjk).matrix : Matrix _ _ ℂ) y x := by
    simp [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  rw [unitaryEquiv_mul] at h1
  change ((cnotPlaced hjk).eval ((cnotPlaced hjk).eval (ket x))).ofLp y = _ at h1
  rw [cnotPlaced_eval_self, ket_apply] at h1
  simpa [Matrix.one_apply] using h1.symm

/-- Coordinatewise action of a placed single-qubit diagonal gate `G` on any state `ψ`. -/
theorem diagSinglePlaced_eval_apply {G : Gate 1} {d : Bool → ℂ}
    (hG : ∀ y x : Fin 1 → Bool,
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y 0 = x 0 then d (x 0) else 0)
    (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((singlePlaced G k).eval ψ).ofLp y = d (y k) * ψ.ofLp y := by
  have hrow (z : Fin n → Bool) :
      ((singlePlaced G k).matrix : Matrix _ _ ℂ) y z = if z = y then d (y k) else 0 := by
    rw [PlacedGate.matrix_apply]
    change (if ∀ m, (¬∃ _ : Fin 1, k = m) → y m = z m then
        (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 k) (z ∘ wire1 k) else 0) = _
    rw [hG]
    by_cases hzy : z = y
    · subst hzy
      simp
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hzy)]
      by_cases hoff : ∀ m, (¬∃ _ : Fin 1, k = m) → y m = z m
      · have hne : y k ≠ z k := by
          intro hk
          apply hzy
          funext m
          by_cases hmk : m = k
          · exact hmk ▸ hk.symm
          · exact (hoff m fun ⟨_, h⟩ ↦ hmk h.symm).symm
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hoff hn)]
        simp [hne]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hoff)]
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, hrow, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]

/-- Coordinatewise action of `phasePlaced φ k` on any state `ψ`. -/
@[simp]
theorem phasePlaced_eval_apply (φ : ℝ) (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((phasePlaced φ k).eval ψ).ofLp y =
      (if y k then Complex.exp (Complex.I * φ) else 1) * ψ.ofLp y := by
  exact diagSinglePlaced_eval_apply (G := phaseGate φ)
    (d := fun b ↦ if b then Complex.exp (Complex.I * φ) else 1) (phaseGate_apply φ) k ψ y

/-- Coordinatewise action of `rzPlaced θ k` on any state `ψ`. -/
@[simp]
theorem rzPlaced_eval_apply (θ : ℝ) (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((rzPlaced θ k).eval ψ).ofLp y =
      Complex.exp (Complex.I * (if y k then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ))) *
        ψ.ofLp y := by
  exact diagSinglePlaced_eval_apply (G := rzGate θ)
    (d := fun b ↦ Complex.exp (Complex.I * (if b then ((θ / 2 : ℝ) : ℂ) else -((θ / 2 : ℝ) : ℂ))))
    (rzGate_apply θ) k ψ y

/-- Coordinatewise action of `hadamardPlaced k` on any state `ψ`. -/
theorem hadamardPlaced_eval_apply (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardPlaced k).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y k false) +
          (if y k then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y k true)) := by
  have hrow (z : Fin n → Bool) :
      ((hadamardPlaced k).matrix : Matrix _ _ ℂ) y z =
        if z = Function.update y k false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if z = Function.update y k true then
          (if y k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [PlacedGate.matrix_apply]
    change (if ∀ m, (¬∃ _ : Fin 1, k = m) → y m = z m then
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 k) (z ∘ wire1 k)
      else 0) = _
    rw [Gate.hadamard_apply]
    by_cases hzf : z = Function.update y k false
    · subst hzf
      simp [Function.update_apply]
    · by_cases hzt : z = Function.update y k true
      · subst hzt
        simp [Function.update_apply, hzf]
      · have hoff : ¬∀ m, (¬∃ _ : Fin 1, k = m) → y m = z m := by
          intro h
          cases hzk : z k
          · apply hzf
            funext m
            by_cases hmk : m = k
            · simp [hmk, hzk]
            · simp [Function.update_of_ne hmk, (h m fun ⟨_, h'⟩ ↦ hmk h'.symm).symm]
          · apply hzt
            funext m
            by_cases hmk : m = k
            · simp [hmk, hzk]
            · simp [Function.update_of_ne hmk, (h m fun ⟨_, h'⟩ ↦ hmk h'.symm).symm]
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hoff),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hzf),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hzt)]
  have hne : Function.update y k false ≠ Function.update y k true := by
    intro h
    have := congrFun h k
    simp at this
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, hrow]
  have hsum : (∑ z : Fin n → Bool,
      (if z = Function.update y k false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if z = Function.update y k true then
          (if y k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0) * ψ.ofLp z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (Function.update y k false) +
        (if y k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ψ.ofLp (Function.update y k true) := by
    rw [Finset.sum_eq_add (Function.update y k false) (Function.update y k true) hne]
    · simp [hne.symm]
    · intro z _ hz
      simp [hz.1, hz.2]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hsum]
  ring

private theorem placedGate_mul_apply_of_disjoint (g₁ g₂ : PlacedGate n)
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) (y x : Fin n → Bool) :
    ((g₁.matrix * g₂.matrix : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  classical
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  let z12 : Fin n → Bool := fun m ↦ if ∃ i, g₂.wires i = m then y m else x m
  by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hoff hn), Finset.sum_eq_single z12]
    · have h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z12 j := by
        intro j hj1
        by_cases hj2 : ∃ i, g₂.wires i = j
        · simp [z12, hj2]
        · simp [z12, hj2, hoff j hj1 hj2]
      have h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z12 j = x j := by
        intro j hj2
        simp [z12, hj2]
      have hz1 : z12 ∘ g₁.wires = x ∘ g₁.wires := by
        funext i
        have : ¬∃ i₂, g₂.wires i₂ = g₁.wires i := fun ⟨i₂, h⟩ ↦ hdisj i i₂ h.symm
        simp [z12, this]
      have hz2 : z12 ∘ g₂.wires = y ∘ g₂.wires := by
        funext i
        simp [z12]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), hz1, hz2]
    · intro z _ hzne
      by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
        · exfalso
          apply hzne
          funext m
          by_cases hm2 : ∃ i, g₂.wires i = m
          · obtain ⟨i₂, rfl⟩ := hm2
            have hm1 : ¬∃ i₁, g₁.wires i₁ = g₂.wires i₂ := fun ⟨i₁, h⟩ ↦ hdisj i₁ i₂ h
            simp [z12, (h1 _ hm1).symm]
          · simp [z12, hm2, h2 m hm2]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hoff)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
    · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
      · exfalso
        exact hoff fun j hj1 hj2 ↦ (h1 j hj1).trans (h2 j hj2)
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_mul]

/-- Two placed gates acting on disjoint sets of qubits commute. -/
theorem placedGate_matrix_comm_of_disjoint (g₁ g₂ : PlacedGate n)
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [placedGate_mul_apply_of_disjoint g₁ g₂ hdisj,
    placedGate_mul_apply_of_disjoint g₂ g₁ (fun i₂ i₁ h ↦ hdisj i₁ i₂ h.symm)]
  have hiff : (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun h j h2 h1 ↦ h j h1 h2, fun h j h1 h2 ↦ h j h2 h1⟩
  exact if_congr hiff (mul_comm _ _) rfl

/-- Two circuits whose gates act on pairwise disjoint qubit sets commute. -/
theorem circuit_matrix_comm_of_disjoint (C₁ C₂ : Circuit n)
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    have hg₁ : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
      have hdisj1 : ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ :=
        fun g₂ hg₂ ↦ hdisj g₁ (List.mem_cons_self ..) g₂ hg₂
      clear ih hdisj
      induction C₂ with
      | nil => simp
      | cons g₂ C₂ ih₂ =>
        simp only [Circuit.matrix_cons]
        have hcomm12 := placedGate_matrix_comm_of_disjoint g₁ g₂
          (hdisj1 g₂ (List.mem_cons_self ..))
        have hcommC₂ := ih₂ (fun b hb ↦ hdisj1 b (List.mem_cons_of_mem _ hb))
        calc g₁.matrix * (Circuit.matrix C₂ * g₂.matrix)
            = (g₁.matrix * Circuit.matrix C₂) * g₂.matrix := (mul_assoc ..).symm
          _ = (Circuit.matrix C₂ * g₁.matrix) * g₂.matrix := by rw [hcommC₂]
          _ = Circuit.matrix C₂ * (g₁.matrix * g₂.matrix) := mul_assoc ..
          _ = Circuit.matrix C₂ * (g₂.matrix * g₁.matrix) := by rw [hcomm12]
          _ = (Circuit.matrix C₂ * g₂.matrix) * g₁.matrix := (mul_assoc ..).symm
    have hC₁ := ih (fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem _ ha) b hb)
    simp only [Circuit.matrix_cons]
    calc (Circuit.matrix C₁ * g₁.matrix) * Circuit.matrix C₂
        = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := mul_assoc ..
      _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by rw [hg₁]
      _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := (mul_assoc ..).symm
      _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by rw [hC₁]
      _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := mul_assoc ..

end PlacedGates

/-! ### Uniform superposition, phase superpositions, and QAOA ansatz -/

section QAOAStates

variable {n : ℕ}

/-- Equal superposition `|ψ₀⟩ = 2^{-n/2} ∑_x |x⟩` of all `n`-qubit computational basis states. -/
noncomputable def uniformState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)))

/-- Amplitude of `uniformState n` on any basis string `x`. -/
theorem uniformState_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformState n).ofLp x = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- A uniform-amplitude `n`-qubit superposition whose relative phase `φ(x_S)` depends only on the
qubit coordinates in `S ⊆ Fin n` (Theorem 1 of `arXiv:2106.02812`). -/
noncomputable def phaseSuperposition (n : ℕ) (S : Finset (Fin n)) (φ : (S → Bool) → ℝ) :
    Qubits n :=
  WithLp.toLp 2 (fun x : Fin n → Bool ↦
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ (fun i ↦ x i.1) : ℂ)))

/-- Amplitude of `phaseSuperposition n S φ` on any basis string `x`. -/
theorem phaseSuperposition_apply (n : ℕ) (S : Finset (Fin n)) (φ : (S → Bool) → ℝ)
    (x : Fin n → Bool) :
    (phaseSuperposition n S φ).ofLp x =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ (fun i ↦ x i.1) : ℂ)) := by
  rfl

/-- Every `phaseSuperposition` is a unit vector. -/
theorem norm_phaseSuperposition (n : ℕ) (S : Finset (Fin n)) (φ : (S → Bool) → ℝ) :
    ‖phaseSuperposition n S φ‖ = 1 := by
  have hsq : ‖phaseSuperposition n S φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hnorm (x : Fin n → Bool) :
        ‖(phaseSuperposition n S φ).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      simp only [phaseSuperposition_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (Complex.I * (φ (fun i ↦ x i.1) : ℂ))‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I (φ (fun i ↦ x i.1))
      rw [hexp, mul_one, sq_abs, inv_pow, Real.sq_sqrt h2pos.le]
    simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ h2pos.ne'
  nlinarith [norm_nonneg (phaseSuperposition n S φ)]

/-- `uniformState n` is the phase superposition with empty support `S = ∅` and zero phase. -/
theorem uniformState_eq_phaseSuperposition (n : ℕ) :
    uniformState n = phaseSuperposition n ∅ (fun _ ↦ 0) := by
  ext x
  simp [uniformState_apply, phaseSuperposition_apply]

/-- `uniformState n` is a unit vector. -/
@[simp]
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  rw [uniformState_eq_phaseSuperposition]
  exact norm_phaseSuperposition n ∅ (fun _ ↦ 0)

/-- Depth-1 layer of Hadamard gates applied to all `n` qubits. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map hadamardPlaced

private theorem hadamardPrefix_eval_ket_zero (n : ℕ) :
    ∀ (m : ℕ), m ≤ n →
      Circuit.eval (((List.finRange n).take m).map hadamardPlaced) (ket (fun _ ↦ false)) =
        WithLp.toLp 2 (fun y : Fin n → Bool ↦
          if ∀ i : Fin n, m ≤ i.1 → y i = false then
            (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ)
          else 0)
  | 0, _ => by
    ext y
    simp only [List.take_zero, List.map_nil, Circuit.eval_nil, ket_apply, pow_zero, Real.sqrt_one,
      inv_one, Complex.ofReal_one]
    have hiff : (y = fun _ ↦ false) ↔ ∀ i : Fin n, 0 ≤ i.1 → y i = false := by
      simp [funext_iff]
    exact if_congr hiff rfl rfl
  | m + 1, hm => by
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have htake : (List.finRange n).take (m + 1) =
        (List.finRange n).take m ++ [⟨m, hm_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm_lt)]
      simp
    rw [htake, List.map_append, Circuit.eval_append,
      hadamardPrefix_eval_ket_zero n m (Nat.le_of_succ_le hm)]
    ext y
    simp only [List.map_cons, List.map_nil, Circuit.eval_cons, Circuit.eval_nil,
      hadamardPlaced_eval_apply]
    have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), pow_succ']
    by_cases hy : ∀ i : Fin n, m + 1 ≤ i.1 → y i = false
    · have h1 : ∀ i : Fin n, m ≤ i.1 → Function.update y ⟨m, hm_lt⟩ false i = false := by
        intro i hi
        by_cases him : i = ⟨m, hm_lt⟩
        · simp [him]
        · have hne_val : i.1 ≠ m := fun h ↦ him (Fin.ext h)
          rw [Function.update_of_ne him]
          exact hy i (by omega)
      have h2 : ¬∀ i : Fin n, m ≤ i.1 → Function.update y ⟨m, hm_lt⟩ true i = false := by
        intro h
        have := h ⟨m, hm_lt⟩ (le_refl m)
        simp at this
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero, add_zero, hsqrt]
    · have h1 : ¬∀ i : Fin n, m ≤ i.1 → Function.update y ⟨m, hm_lt⟩ false i = false := by
        intro h
        apply hy
        intro i hi
        have him : i ≠ ⟨m, hm_lt⟩ := by intro heq; subst heq; simp at hi
        simpa [Function.update_of_ne him] using h i (by omega)
      have h2 : ¬∀ i : Fin n, m ≤ i.1 → Function.update y ⟨m, hm_lt⟩ true i = false := by
        intro h
        have := h ⟨m, hm_lt⟩ (le_refl m)
        simp at this
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
      simp

/-- Applying the Hadamard layer `H^{⊗ n}` to `|0ⁿ⟩` prepares `uniformState n` (Section 2). -/
theorem hadamardLayer_eval_ket_zero (n : ℕ) :
    (hadamardLayer n).eval (ket (fun _ ↦ false)) = uniformState n := by
  have htake : (List.finRange n).take n = List.finRange n := by
    simp
  have h := hadamardPrefix_eval_ket_zero n n (le_refl n)
  rw [htake] at h
  ext y
  have h0 : ∀ i : Fin n, n ≤ i.1 → y i = false := fun i hi ↦ absurd hi (not_le.mpr i.2)
  simpa [hadamardLayer, uniformState_apply, h0] using congrFun (congrArg WithLp.ofLp h) y

/-- Pure-state fidelity `P_succ = |⟨ψ | ψ_e⟩|²` (Eq. (16) of `arXiv:2106.02812`). -/
noncomputable def stateFidelity (ψ ψe : Qubits n) : ℝ :=
  ‖inner ℂ ψ ψe‖ ^ 2

/-- Fidelity is nonnegative. -/
theorem stateFidelity_nonneg (ψ ψe : Qubits n) : 0 ≤ stateFidelity ψ ψe :=
  sq_nonneg _

/-- Fidelity of two states is bounded by `‖ψ‖² ‖ψ_e‖²` (hence `≤ 1` for unit states). -/
theorem stateFidelity_le_mul_norm_sq (ψ ψe : Qubits n) :
    stateFidelity ψ ψe ≤ ‖ψ‖ ^ 2 * ‖ψe‖ ^ 2 := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ ψe
  have hsq : ‖inner ℂ ψ ψe‖ ^ 2 ≤ (‖ψ‖ * ‖ψe‖) ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ ψ ψe), norm_nonneg ψ, norm_nonneg ψe]
  simpa [stateFidelity, mul_pow] using hsq

/-- Identical unit states have fidelity `1`. -/
@[simp]
theorem stateFidelity_self_of_norm_eq_one {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    stateFidelity ψ ψ = 1 := by
  simp [stateFidelity, inner_self_eq_norm_sq_to_K, hψ]

/-! ### Max-Cut Problem Hamiltonian, Mixer Hamiltonian, and Depth-`p` QAOA Ansatz -/

/-- Single-qubit Pauli-`Z` operator `Z_k` acting on qubit `k` of an `n`-qubit register. -/
noncomputable def pauliZOn (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((singlePlaced Gate.pauliZ k).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Single-qubit Pauli-`X` operator `X_k` acting on qubit `k` of an `n`-qubit register. -/
noncomputable def pauliXOn (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((singlePlaced Gate.not k).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Matrix entries of `pauliZOn k`: diagonal with eigenvalue `(-1)^{x_k}`. -/
@[simp]
theorem pauliZOn_apply (k : Fin n) (y x : Fin n → Bool) :
    pauliZOn k y x = if y = x then (if x k then -1 else 1) else 0 := by
  rw [pauliZOn, PlacedGate.matrix_apply]
  change (if ∀ m, (¬∃ _ : Fin 1, k = m) → y m = x m then
      (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 k) (x ∘ wire1 k)
    else 0) = _
  rw [Gate.pauliZ_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hyx)]
    by_cases hoff : ∀ m, (¬∃ _ : Fin 1, k = m) → y m = x m
    · have hne : y k ≠ x k := by
        intro hk
        apply hyx
        funext m
        by_cases hmk : m = k
        · exact hmk ▸ hk
        · exact hoff m fun ⟨_, h⟩ ↦ hmk h.symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hoff hn)]
      simp [hne]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hoff)]

/-- Edge Hamiltonian `(I - Z_j Z_k) / 2` for an edge `(j, k)` (Eq. (2) of `main.tex:84–88`;
`arXiv:2106.02812v4` printed an overall minus sign, equivalent under `γ ↦ -γ`). -/
noncomputable def edgeHamiltonian (j k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 - pauliZOn j * pauliZOn k)

/-- `edgeHamiltonian j k` is diagonal with entry `1` if `x_j ≠ x_k` (cut edge) and `0` otherwise. -/
@[simp]
theorem edgeHamiltonian_apply (j k : Fin n) (y x : Fin n → Bool) :
    edgeHamiltonian j k y x = if y = x then (if (x j ^^ x k) then 1 else 0) else 0 := by
  simp only [edgeHamiltonian, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply, pauliZOn_apply, smul_eq_mul]
  have hmul : (∑ z : Fin n → Bool,
      (if y = z then (if z j then (-1 : ℂ) else 1) else 0) *
      (if z = x then (if x k then (-1 : ℂ) else 1) else 0)) =
      if y = x then (if x j then (-1 : ℂ) else 1) * (if x k then (-1 : ℂ) else 1) else 0 := by
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul]
  by_cases hyx : y = x
  · subst hyx
    cases y j <;> cases y k <;> norm_num
  · simp [hyx]

/-- `edgeHamiltonian j k` is symmetric in `j` and `k`. -/
theorem edgeHamiltonian_symm (j k : Fin n) : edgeHamiltonian j k = edgeHamiltonian k j := by
  ext y x
  simp [Bool.xor_comm]

/-- Indicator `1` iff the endpoints of `e = s(j, k)` lie on opposite sides of the cut `x`. -/
def edgeCutIndicator (e : Sym2 (Fin n)) (x : Fin n → Bool) : Bool :=
  Sym2.lift ⟨fun j k ↦ xor (x j) (x k), fun _ _ ↦ Bool.xor_comm _ _⟩ e

@[simp]
theorem edgeCutIndicator_mk (j k : Fin n) (x : Fin n → Bool) :
    edgeCutIndicator s(j, k) x = xor (x j) (x k) := by
  rfl

/-- Weighted cut value `∑_{e ∈ E} w(e) · 1_{e cut by x}` of bitstring `x` on graph `G`. -/
def cutWeight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ e ∈ G.edgeFinset, if edgeCutIndicator e x then w e else 0

/-- Unweighted cut size of bitstring `x` on graph `G`. -/
def cutValue (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) : ℕ :=
  (G.edgeFinset.filter (fun e ↦ edgeCutIndicator e x)).card

/-- For unit weights `w = 1`, `cutWeight` equals `cutValue`. -/
theorem cutWeight_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :
    cutWeight G (fun _ ↦ 1) x = (cutValue G x : ℝ) := by
  simp [cutWeight, cutValue]

/-- Edge Hamiltonian lifted to an undirected edge `e : Sym2 (Fin n)`. -/
noncomputable def sym2EdgeHamiltonian (e : Sym2 (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Sym2.lift ⟨edgeHamiltonian, edgeHamiltonian_symm⟩ e

@[simp]
theorem sym2EdgeHamiltonian_mk (j k : Fin n) :
    sym2EdgeHamiltonian s(j, k) = edgeHamiltonian j k := by
  rfl

/-- Weighted Max-Cut problem Hamiltonian `H_P = (1/2) ∑_{(j,k) ∈ E} w_{jk} (I - Z_j Z_k)`
(Eq. (2) of `main.tex:84–88`; `arXiv:2106.02812v4` printed `-(1/2)`, equivalent under `γ ↦ -γ`). -/
noncomputable def problemHamiltonian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, (w e : ℂ) • sym2EdgeHamiltonian e

/-- `problemHamiltonian G w` is diagonal with eigenvalue `cutWeight G w x` on `|x⟩`. -/
theorem problemHamiltonian_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (y x : Fin n → Bool) :
    problemHamiltonian G w y x = if y = x then (cutWeight G w x : ℂ) else 0 := by
  simp only [problemHamiltonian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cutWeight,
    Complex.ofReal_sum]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ j k =>
      simp only [sym2EdgeHamiltonian_mk, edgeHamiltonian_apply, ↓reduceIte, edgeCutIndicator_mk]
      cases y j ^^ y k <;> simp
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hyx)]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ j k => simp [hyx]

/-- Standard QAOA mixer Hamiltonian `H_M = ∑_i X_i` (Section 1 of `arXiv:2106.02812`). -/
noncomputable def mixerHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, pauliXOn i

/-- Diagonal unitary `exp(-i γ (I - Z_j Z_k) / 2)` for a single edge `(j, k)`. -/
noncomputable def edgeCostUnitary (j k : Fin n) (γ : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (fun x : Fin n → Bool ↦
      if x j ^^ x k then Complex.exp (-Complex.I * (γ : ℂ)) else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        cases y j ^^ y k
        · simp
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have h0 : -Complex.I * (γ : ℂ) + (starRingEnd ℂ) (-Complex.I * (γ : ℂ)) = 0 := by
            simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
            ring
          rw [h0, Complex.exp_zero]
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Matrix entries of `edgeCostUnitary j k γ`. -/
@[simp]
theorem edgeCostUnitary_apply (j k : Fin n) (γ : ℝ) (y x : Fin n → Bool) :
    (edgeCostUnitary j k γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x j ^^ x k then Complex.exp (-Complex.I * (γ : ℂ)) else 1) else 0 := by
  by_cases hyx : y = x
  · subst hyx
    simp [edgeCostUnitary]
  · simp [edgeCostUnitary, hyx]

/-- `edgeCostUnitary j k γ` is symmetric in `j` and `k`. -/
theorem edgeCostUnitary_symm (j k : Fin n) (γ : ℝ) :
    edgeCostUnitary j k γ = edgeCostUnitary k j γ := by
  apply Subtype.ext
  ext y x
  simp [Bool.xor_comm]

/-- `edgeCostUnitary` lifted to an undirected edge `e : Sym2 (Fin n)`. -/
noncomputable def sym2EdgeCostUnitary (e : Sym2 (Fin n)) (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun j k ↦ edgeCostUnitary j k γ, fun j k ↦ edgeCostUnitary_symm j k γ⟩ e

@[simp]
theorem sym2EdgeCostUnitary_mk (j k : Fin n) (γ : ℝ) :
    sym2EdgeCostUnitary s(j, k) γ = edgeCostUnitary j k γ := by
  rfl

/-- Diagonal cost-Hamiltonian unitary `exp(-i γ H_P)` for weighted graph `(G, w)`. -/
noncomputable def costUnitary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (γ : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (fun x : Fin n → Bool ↦
      Complex.exp (-Complex.I * (γ : ℂ) * (cutWeight G w x : ℂ))), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : -Complex.I * (γ : ℂ) * (cutWeight G w y : ℂ) +
            (starRingEnd ℂ) (-Complex.I * (γ : ℂ) * (cutWeight G w y : ℂ)) = 0 := by
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [h0, Complex.exp_zero]
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Unweighted Max-Cut cost unitary `exp(-i γ H_P)` with `w_{jk} = 1`. -/
noncomputable def unweightedCostUnitary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  costUnitary G (fun _ ↦ 1) γ

/-- Coordinatewise action of `costUnitary G w γ` on any `n`-qubit state `ψ`. -/
@[simp]
theorem costUnitary_eval_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (γ : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (costUnitary G w γ) ψ).ofLp y =
      Complex.exp (-Complex.I * (γ : ℂ) * (cutWeight G w y : ℂ)) * ψ.ofLp y := by
  simp [unitaryEquiv_apply, costUnitary, mulVec_diagonal]

/-- Edge cost unitaries commute pairwise because they are diagonal in the computational basis. -/
theorem sym2EdgeCostUnitary_comm (e₁ e₂ : Sym2 (Fin n)) (γ : ℝ) :
    sym2EdgeCostUnitary e₁ γ * sym2EdgeCostUnitary e₂ γ =
      sym2EdgeCostUnitary e₂ γ * sym2EdgeCostUnitary e₁ γ := by
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [sym2EdgeCostUnitary_mk, Submonoid.coe_mul, edgeCostUnitary,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      exact mul_comm _ _

/-- Product factorization of the cost unitary over any list of undirected edges:
`∏_{e ∈ L} exp(-i γ (I - Z_e)/2)` is diagonal with exponent `-i γ ∑_{e ∈ L} 1_{e cut}`. -/
theorem list_prod_sym2EdgeCostUnitary_apply (L : List (Sym2 (Fin n))) (γ : ℝ)
    (y x : Fin n → Bool) :
    ((L.map (fun e ↦ sym2EdgeCostUnitary e γ)).prod : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        Complex.exp (-Complex.I * (γ : ℂ) *
          ((L.map (fun e ↦ if edgeCutIndicator e x then (1 : ℂ) else 0)).sum))
      else 0 := by
  induction L with
  | nil =>
    simp [Matrix.one_apply]
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.mul_apply, List.sum_cons]
    induction e using Sym2.ind with
    | _ j k =>
      simp only [sym2EdgeCostUnitary_mk, edgeCostUnitary_apply, edgeCutIndicator_mk]
      rw [Finset.sum_eq_single y]
      · rw [ih]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte]
          cases y j ^^ y k
          · simp
          · simp only [↓reduceIte, ← Complex.exp_add]
            congr 1
            ring
        · simp [hyx]
      · intro z _ hzy
        simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Factorization `exp(-i γ H_P) = ∏_{e ∈ E} exp(-i γ (I - Z_e) / 2)` for any enumeration `L`
of `G`'s edge set (`main.tex:146`). -/
theorem unweightedCostUnitary_eq_list_prod (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) {L : List (Sym2 (Fin n))} (hnodup : L.Nodup)
    (hmem : ∀ e, e ∈ G.edgeSet ↔ e ∈ L) :
    unweightedCostUnitary G γ = (L.map (fun e ↦ sym2EdgeCostUnitary e γ)).prod := by
  apply Subtype.ext
  ext y x
  rw [list_prod_sym2EdgeCostUnitary_apply]
  simp only [unweightedCostUnitary, costUnitary, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    congr 2
    have hfinset : G.edgeFinset = L.toFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hmem e]
    rw [cutWeight, hfinset, Complex.ofReal_sum, List.sum_toFinset _ hnodup]
    congr 1
    exact List.map_congr_left fun e _ ↦ by cases edgeCutIndicator e y <;> simp
  · simp [hyx]

/-- Depth-1 mixer circuit realizing `exp(-i β H_M)` via simultaneous `R_x(2β)` gates on all
qubits. -/
noncomputable def mixerCircuit (n : ℕ) (β : ℝ) : Circuit n :=
  (List.finRange n).map (rxPlaced (2 * β))

/-- Single QAOA layer `exp(-i β H_M) exp(-i γ H_P)` acting on `n`-qubit states. -/
noncomputable def qaoaLayer (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ β : ℝ) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  (unitaryEquiv (unweightedCostUnitary G γ)).trans (mixerCircuit n β).eval

/-- Depth-`p` QAOA ansatz `|ψ(γ, β)⟩ = (∏_{l=1}^p e^{-i β_l H_M} e^{-i γ_l H_P}) |ψ₀⟩`
(Eq. (1) of `arXiv:2106.02812`). -/
noncomputable def qaoaAnsatz (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Qubits n
  | 0, _, _ => uniformState n
  | p + 1, γ, β =>
      qaoaLayer G (γ (Fin.last p)) (β (Fin.last p))
        (qaoaAnsatz G p (fun i ↦ γ (Fin.castSucc i)) (fun i ↦ β (Fin.castSucc i)))

/-- Every depth-`p` QAOA ansatz state is a unit vector. -/
theorem norm_qaoaAnsatz (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (γ β : Fin p → ℝ) :
    ‖qaoaAnsatz G p γ β‖ = 1 := by
  induction p with
  | zero => exact norm_uniformState n
  | succ p ih =>
    simp only [qaoaAnsatz, LinearIsometryEquiv.norm_map]
    exact ih _ _

/-- For `p = 1`, `qaoaAnsatz` applies a single cost unitary followed by the mixer circuit to
`|ψ₀⟩`. -/
theorem qaoaAnsatz_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ β : ℝ) :
    qaoaAnsatz G 1 (fun _ ↦ γ) (fun _ ↦ β) =
      (mixerCircuit n β).eval (unitaryEquiv (unweightedCostUnitary G γ) (uniformState n)) := by
  rfl

end QAOAStates

end Papers.arxiv_2106_02812
