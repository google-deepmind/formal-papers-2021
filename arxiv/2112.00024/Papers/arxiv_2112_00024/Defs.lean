module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Core Definitions for "Quantum Computational Advantage Implies Contextuality" (`arXiv:2112.00024`)

This module formalizes the mathematical framework of Farid Shahandeh's *Quantum computational
advantage implies contextuality* (`arXiv:2112.00024`, `main.tex`),
built directly on the canonical quantum-circuit, density-matrix, complexity-class, and
Markov-kernel carriers of `CslibFrontier` and `Mathlib`.

## Main definitions

* `Papers.arxiv_2112_00024.PureState`: rank-1 density matrices `|ψ⟩⟨ψ|` on
  `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2112_00024.SubsetMeas`: computational-basis measurement of `m ≤ n` chosen wires
  (`main.tex:204-205`, Eq. (1)), with outcome distribution `SubsetMeas.outcomePMF`, marginal
  probability `SubsetMeas.circuitMarginalProb`, and trace formula
  `SubsetMeas.circuitMarginalProb_eq_trace`.
* `Papers.arxiv_2112_00024.OperationalCircuitTheory`: abstract operational specification of
  preparations, a transformation monoid, measurements, and empirical outcome distributions.
* `Papers.arxiv_2112_00024.OntologicalModel`: measure-theoretic ontological model with
  probability distributions `μ(λ | P)`, compositional Markov kernels `τ(λ' | λ, T)`, and
  measurement response kernels `ξ(x | λ, M)` reproducing Eq. (2) (`main.tex:221-237`).
* `Papers.arxiv_2112_00024.OntologicalModel.IsPrepNoncontextual`,
  `IsTransNoncontextual`, `IsMeasNoncontextual`, `IsNCOM`: broad noncontextuality conditions
  (`main.tex:276-286`).
* `Papers.arxiv_2112_00024.IsOntologicallyNoncontextual`: Definition 1 (`main.tex:288-289`).
* `Papers.arxiv_2112_00024.quantumCircuitTheory`, `fullQuantumCircuitTheory`,
  `uniformFamilyCircuitTheory`: operational quantum circuit theories over arbitrary gate sets,
  all unitaries, and the `Cslib.Quantum.UniformCircuitFamily` gate set `{H, NOT, CNOT, Toffoli}`.
* `Papers.arxiv_2112_00024.IsOntologicallyNoncontextualAlgorithm`: Definition 2
  (`main.tex:292-293`) for `Cslib.Quantum.UniformCircuitFamily`.
* `Papers.arxiv_2112_00024.MainClaim`: the literal statement of the Theorem (`main.tex:308-310`)
  connecting `Cslib.Complexity.BQP` vs `Cslib.Complexity.BPP` to
  `IsOntologicallyNoncontextualAlgorithm`.

## Main results

* `Papers.arxiv_2112_00024.SubsetMeas.circuitMarginalProb_eq_trace`: Eq. (1) (`main.tex:207-212`)
  matches the density-matrix trace formula `Tr((|y⟩⟨y| ⊗ I) U |x⟩⟨x| U†)`.
* `Papers.arxiv_2112_00024.OntologicalModel.reproduces_lintegral`: Eq. (2) (`main.tex:232-234`)
  in explicit iterated Lebesgue integral form.
* `Papers.arxiv_2112_00024.SubsetMeas.circuitMarginalProb_firstQubit_eq_acceptProb`: bridges
  `SubsetMeas` on wire `0` directly to `Cslib.Quantum.acceptProb`.
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib.Quantum Cslib.Complexity MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal ProbabilityTheory

/-! ### Pure quantum states and computational-basis subset measurements (Eq. 1) -/

/-- A pure `n`-qubit quantum state represented gauge-invariantly as its rank-1 density matrix
`|ψ⟩⟨ψ|` on `Cslib.Quantum.Qubits n`. -/
abbrev PureState (n : ℕ) : Type :=
  { ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ //
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ ρ = pureState ψ }

namespace PureState

/-- Construct the pure state `|ψ⟩⟨ψ|` from a unit state vector `ψ : Qubits n`. -/
noncomputable def ofUnit {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : PureState n :=
  ⟨pureState ψ, ψ, hψ, rfl⟩

/-- The underlying matrix of `ofUnit ψ hψ` is `pureState ψ`. -/
@[simp] theorem val_ofUnit {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (ofUnit ψ hψ).1 = pureState ψ := by
  rfl

/-- Equal unit vectors define equal pure states. -/
theorem ofUnit_congr {n : ℕ} {ψ₁ ψ₂ : Qubits n} {h₁ : ‖ψ₁‖ = 1} {h₂ : ‖ψ₂‖ = 1}
    (h : ψ₁ = ψ₂) : ofUnit ψ₁ h₁ = ofUnit ψ₂ h₂ := by
  subst h
  rfl

/-- The computational basis pure state `|x⟩⟨x|`. -/
noncomputable def ofKet {n : ℕ} (x : Fin n → Bool) : PureState n :=
  ofUnit (ket x) (norm_ket x)

/-- `ofKet x` agrees with `ofUnit (ket x)`. -/
theorem ofKet_eq_ofUnit {n : ℕ} (x : Fin n → Bool) :
    ofKet x = ofUnit (ket x) (norm_ket x) := by
  rfl

/-- Every pure state is a density matrix. -/
theorem isDensityMatrix {n : ℕ} (ρ : PureState n) : IsDensityMatrix ρ.1 := by
  rcases ρ.2 with ⟨ψ, hψ, hρ⟩
  rw [hρ]
  exact isDensityMatrix_pureState hψ

/-- Unitary evolution on pure states: `ρ ↦ U ρ U†`. -/
noncomputable def evolve {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (ρ : PureState n) :
    PureState n :=
  ⟨(U : Matrix _ _ ℂ) * ρ.1 * (U : Matrix _ _ ℂ)ᴴ, by
    rcases ρ.2 with ⟨ψ, hψ, hρ⟩
    refine ⟨unitaryEquiv U ψ, ?_, ?_⟩
    · rw [(unitaryEquiv U).norm_map, hψ]
    · rw [hρ]
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, unitaryEquiv_apply,
        mulVec, dotProduct, star_sum, star_mul', sum_mul, mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring⟩

/-- Unitary evolution of `|ψ⟩⟨ψ|` equals `|U ψ⟩⟨U ψ|`. -/
theorem evolve_ofUnit {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) :
    evolve U (ofUnit ψ hψ) = ofUnit (unitaryEquiv U ψ) (by rw [(unitaryEquiv U).norm_map, hψ]) := by
  apply Subtype.ext
  change (U : Matrix _ _ ℂ) * pureState ψ * (U : Matrix _ _ ℂ)ᴴ = pureState (unitaryEquiv U ψ)
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, unitaryEquiv_apply,
    mulVec, dotProduct, star_sum, star_mul', sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

/-- Unitary evolution of a computational basis pure state `|x⟩⟨x|`. -/
theorem evolve_ofKet {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool) :
    evolve U (ofKet x) =
      ofUnit (unitaryEquiv U (ket x)) (by rw [(unitaryEquiv U).norm_map, norm_ket]) :=
  evolve_ofUnit U (ket x) (norm_ket x)

@[simp] theorem evolve_one {n : ℕ} (ρ : PureState n) : evolve (1 : unitaryGroup _ ℂ) ρ = ρ := by
  apply Subtype.ext
  change (1 : Matrix _ _ ℂ) * ρ.1 * (1 : Matrix _ _ ℂ)ᴴ = ρ.1
  simp

theorem evolve_mul {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) (ρ : PureState n) :
    evolve (U * V) ρ = evolve U (evolve V ρ) := by
  apply Subtype.ext
  change ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ)) * ρ.1 *
      ((U : Matrix _ _ ℂ) * (V : Matrix _ _ ℂ))ᴴ =
    (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * ρ.1 * (V : Matrix _ _ ℂ)ᴴ) *
      (U : Matrix _ _ ℂ)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The diagonal probability `⟨y| ρ |y⟩ = (ρ y y).re` of obtaining basis outcome `y`. -/
noncomputable def diagProb {n : ℕ} (ρ : PureState n) (y : Fin n → Bool) : ℝ :=
  (ρ.1 y y).re

theorem diagProb_ofUnit {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (y : Fin n → Bool) :
    diagProb (ofUnit ψ hψ) y = ‖ψ.ofLp y‖ ^ 2 := by
  simp only [diagProb, ofUnit, pureState_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem diagProb_nonneg {n : ℕ} (ρ : PureState n) (y : Fin n → Bool) : 0 ≤ diagProb ρ y := by
  rcases ρ.2 with ⟨ψ, hψ, hρ⟩
  have h : ρ = ofUnit ψ hψ := Subtype.ext hρ
  rw [h, diagProb_ofUnit]
  positivity

theorem sum_diagProb {n : ℕ} (ρ : PureState n) : ∑ y : Fin n → Bool, diagProb ρ y = 1 := by
  rcases ρ.2 with ⟨ψ, hψ, hρ⟩
  have h : ρ = ofUnit ψ hψ := Subtype.ext hρ
  simp_rw [h, diagProb_ofUnit]
  rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]

/-- Full computational-basis measurement distribution of a pure state. -/
noncomputable def basisPMF {n : ℕ} (ρ : PureState n) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (diagProb ρ y)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => diagProb_nonneg ρ y), sum_diagProb,
      ENNReal.ofReal_one]

@[simp] theorem basisPMF_apply {n : ℕ} (ρ : PureState n) (y : Fin n → Bool) :
    basisPMF ρ y = ENNReal.ofReal (diagProb ρ y) := by
  simp [basisPMF]

theorem basisPMF_ofUnit {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    basisPMF (ofUnit ψ hψ) = Cslib.Quantum.measure ψ hψ := by
  ext y
  simp [diagProb_ofUnit]

/-- Continuity of `evolve U` in the subspace topology on `PureState n`. -/
@[fun_prop] theorem continuous_evolve {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    Continuous (evolve U) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun ρ : PureState n => (U : Matrix _ _ ℂ) * ρ.1) :=
    continuous_const.mul continuous_subtype_val
  exact h1.mul continuous_const

/-- Continuity of `diagProb · y` in the subspace topology on `PureState n`. -/
@[fun_prop] theorem continuous_diagProb {n : ℕ} (y : Fin n → Bool) :
    Continuous (fun ρ : PureState n => diagProb ρ y) := by
  unfold diagProb
  exact Complex.continuous_re.comp
    ((continuous_apply y).comp ((continuous_apply y).comp continuous_subtype_val))

end PureState

/-- A computational-basis measurement `M(m)` of `m ≤ n` selected wires of an `n`-qubit register
(`main.tex:204-205`), tracing out the remaining `n - m` qubits. -/
@[ext] structure SubsetMeas (n : ℕ) where
  /-- Number of measured qubits. -/
  numQubits : ℕ
  /-- Distinct wires measured in order. -/
  wires : Fin numQubits ↪ Fin n

namespace SubsetMeas

/-- The number of measured qubits never exceeds `n`. -/
theorem numQubits_le {n : ℕ} (M : SubsetMeas n) : M.numQubits ≤ n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective M.wires M.wires.injective

/-- Full computational-basis measurement of all `n` qubits. -/
@[expose] def full (n : ℕ) : SubsetMeas n where
  numQubits := n
  wires := Function.Embedding.refl (Fin n)

@[simp] theorem numQubits_full (n : ℕ) : (full n).numQubits = n := rfl

theorem wires_full (n : ℕ) (i : Fin n) : (full n).wires i = i := rfl

/-- Measurement of a single qubit `i : Fin n`. -/
def single {n : ℕ} (i : Fin n) : SubsetMeas n where
  numQubits := 1
  wires := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Measurement of the first `m ≤ n` qubits (`main.tex:204-205`). -/
def prefixWires {n : ℕ} (m : ℕ) (hm : m ≤ n) : SubsetMeas n where
  numQubits := m
  wires := Fin.castLEEmb hm

/-- The projector `|y⟩⟨y| ⊗ I` on `ℂ^{{0,1}^n}` for measuring outcome `y : List Bool` on `M`. -/
noncomputable def projector {n : ℕ} (M : SubsetMeas n) (y : List Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun z => if List.ofFn (z ∘ M.wires) = y then (1 : ℂ) else 0

/-- Marginal outcome distribution (as a `PMF (List Bool)`) obtained by applying `M` to a pure
state `ρ`. -/
noncomputable def outcomePMF {n : ℕ} (M : SubsetMeas n) (ρ : PureState n) : PMF (List Bool) :=
  (PureState.basisPMF ρ).map (fun z => List.ofFn (z ∘ M.wires))

/-- Real-valued marginal outcome probability `p(y | ρ, M)`. -/
noncomputable def outcomeProb {n : ℕ} (M : SubsetMeas n) (ρ : PureState n) (y : List Bool) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
    PureState.diagProb ρ z

theorem outcomeProb_nonneg {n : ℕ} (M : SubsetMeas n) (ρ : PureState n) (y : List Bool) :
    0 ≤ outcomeProb M ρ y :=
  show 0 ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
      PureState.diagProb ρ z from
    sum_nonneg fun _ _ => PureState.diagProb_nonneg ρ _

/-- Outcome probability of a unit state vector `ψ` under subset measurement `M`. -/
theorem outcomeProb_ofUnit {n : ℕ} (M : SubsetMeas n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (y : List Bool) :
    outcomeProb M (PureState.ofUnit ψ hψ) y =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
        ‖ψ.ofLp z‖ ^ 2 := by
  change (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
      PureState.diagProb (PureState.ofUnit ψ hψ) z) = _
  simp only [PureState.diagProb_ofUnit]

/-- Measuring a computational basis state `|x⟩` on wires `M` gives `List.ofFn (x ∘ M.wires)`
with probability `1`. -/
theorem outcomeProb_ofKet {n : ℕ} (M : SubsetMeas n) (x : Fin n → Bool) (y : List Bool) :
    outcomeProb M (PureState.ofKet x) y = if List.ofFn (x ∘ M.wires) = y then 1 else 0 := by
  classical
  rw [PureState.ofKet, outcomeProb_ofUnit M]
  have hterm : ∀ z : Fin n → Bool, ‖(ket x).ofLp z‖ ^ 2 = if z = x then (1 : ℝ) else 0 :=
    fun z => by
      rw [ket_apply]
      split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem outcomePMF_apply {n : ℕ} (M : SubsetMeas n) (ρ : PureState n) (y : List Bool) :
    outcomePMF M ρ y = ENNReal.ofReal (outcomeProb M ρ y) := by
  classical
  change ((PureState.basisPMF ρ).map (fun z => List.ofFn (z ∘ M.wires))) y =
    ENNReal.ofReal (outcomeProb M ρ y)
  simp only [PMF.map_apply, tsum_fintype, PureState.basisPMF_apply, outcomeProb]
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => PureState.diagProb_nonneg ρ z)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext z
  simp [eq_comm]

/-- Trace formula for `SubsetMeas`: `p(y | ρ, M) = Re(Tr((|y⟩⟨y| ⊗ I) ρ))`. -/
theorem outcomeProb_eq_trace {n : ℕ} (M : SubsetMeas n) (ρ : PureState n) (y : List Bool) :
    ((outcomeProb M ρ y : ℝ) : ℂ) = (projector M y * ρ.1).trace := by
  classical
  rcases ρ.2 with ⟨ψ, hψ, hρ⟩
  have hdiag : ∀ z : Fin n → Bool, ((PureState.diagProb ρ z : ℝ) : ℂ) = ρ.1 z z := by
    intro z
    have h1 : ρ = PureState.ofUnit ψ hψ := Subtype.ext hρ
    rw [h1, PureState.diagProb_ofUnit]
    simp only [PureState.ofUnit, pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  simp only [outcomeProb, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply,
    projector, Matrix.diagonal_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [hdiag]

/-- Continuity of `ρ ↦ outcomeProb M ρ y` on `PureState n`. -/
@[fun_prop] theorem continuous_outcomeProb {n : ℕ} (M : SubsetMeas n) (y : List Bool) :
    Continuous (fun ρ : PureState n => outcomeProb M ρ y) := by
  change Continuous (fun ρ : PureState n =>
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => List.ofFn (z ∘ M.wires) = y),
      PureState.diagProb ρ z)
  fun_prop

/-- Eq. (1) (`main.tex:207-212`): probability of outcome `y` when running circuit `C` from
computational basis input `x` and measuring wires `M`. -/
noncomputable def circuitMarginalProb {n : ℕ} (C : Circuit n) (x : Fin n → Bool)
    (M : SubsetMeas n) (y : List Bool) : ℝ :=
  outcomeProb M (PureState.evolve C.matrix (PureState.ofKet x)) y

/-- Eq. (1) (`main.tex:207-212`) equals the trace `Tr((|y⟩⟨y| ⊗ I) U |x⟩⟨x| U†)`. -/
theorem circuitMarginalProb_eq_trace {n : ℕ} (C : Circuit n) (x : Fin n → Bool)
    (M : SubsetMeas n) (y : List Bool) :
    ((circuitMarginalProb C x M y : ℝ) : ℂ) =
      (projector M y *
        ((C.matrix : Matrix _ _ ℂ) * pureState (ket x) * (C.matrix : Matrix _ _ ℂ)ᴴ)).trace :=
  outcomeProb_eq_trace M (PureState.evolve C.matrix (PureState.ofKet x)) y

/-- Measuring wire `0` in state `1` agrees with `Cslib.Quantum.acceptProb`. -/
theorem circuitMarginalProb_firstQubit_eq_acceptProb {m : ℕ} (hm : 0 < m)
    (gs : List GateCode) (x : List Bool) :
    circuitMarginalProb (Circuit.ofCodes m gs) (inputState m x)
      (single ⟨0, hm⟩) [true] =
      Cslib.Quantum.acceptProb m gs x := by
  classical
  simp only [circuitMarginalProb, outcomeProb, PureState.ofKet, PureState.evolve_ofUnit,
    PureState.diagProb_ofUnit, Cslib.Quantum.acceptProb, Cslib.Quantum.measureProb]
  refine Finset.sum_congr ?_ fun z _ => rfl
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_succ,
    List.ofFn_zero, single, Function.comp_apply, List.cons.injEq, and_true,
    Cslib.Quantum.mem_accepting hm]
  rfl

end SubsetMeas

/-! ### Operational circuit theories and ontological models (Eq. 2 & Defs. 1–2) -/

/-- An abstract operational circuit theory specifying preparation procedures, a transformation
monoid (`compTrans t₂ t₁` denotes `t₁` followed by `t₂`), measurement procedures, a discrete
outcome space, and empirical probabilities `prob p t m` (`main.tex:221-237`). -/
@[ext] structure OperationalCircuitTheory where
  /-- Preparation procedures. -/
  Prep : Type
  /-- Transformation procedures (circuit segments). -/
  Trans : Type
  /-- Measurement procedures. -/
  Meas : Type
  /-- Measurement outcomes. -/
  Outcome : Type
  /-- Countability of the outcome space. -/
  [countableOutcome : Countable Outcome]
  /-- Identity (empty) transformation. -/
  idTrans : Trans
  /-- Sequential composition: `compTrans t₂ t₁` applies `t₁` then `t₂`. -/
  compTrans : Trans → Trans → Trans
  /-- Left identity of sequential composition. -/
  comp_id : ∀ t, compTrans idTrans t = t
  /-- Right identity of sequential composition. -/
  id_comp : ∀ t, compTrans t idTrans = t
  /-- Associativity of sequential composition. -/
  comp_assoc : ∀ t₃ t₂ t₁, compTrans (compTrans t₃ t₂) t₁ = compTrans t₃ (compTrans t₂ t₁)
  /-- Empirical outcome distribution `p(· | P, T, M)`. -/
  prob : Prep → Trans → Meas → PMF Outcome

scoped instance instCountableOutcome (O : OperationalCircuitTheory) : Countable O.Outcome :=
  O.countableOutcome

namespace OperationalCircuitTheory

/-- Preparation operational equivalence (`main.tex:277`): `P₁` and `P₂` yield identical
statistics across all transformations, measurements, and outcomes. -/
@[expose] def PrepEquiv (O : OperationalCircuitTheory) (p₁ p₂ : O.Prep) : Prop :=
  ∀ (t : O.Trans) (m : O.Meas) (x : O.Outcome), O.prob p₁ t m x = O.prob p₂ t m x

/-- Transformation operational equivalence (`main.tex:282`): `T₁` and `T₂` yield identical
statistics when embedded in any surrounding circuit context `(tPre, tPost)`. -/
@[expose] def TransEquiv (O : OperationalCircuitTheory) (t₁ t₂ : O.Trans) : Prop :=
  ∀ (p : O.Prep) (tPre tPost : O.Trans) (m : O.Meas) (x : O.Outcome),
    O.prob p (O.compTrans tPost (O.compTrans t₁ tPre)) m x =
      O.prob p (O.compTrans tPost (O.compTrans t₂ tPre)) m x

/-- Measurement operational equivalence (`main.tex:285`): `M₁` and `M₂` yield identical
statistics across all preparations, transformations, and outcomes. -/
@[expose] def MeasEquiv (O : OperationalCircuitTheory) (m₁ m₂ : O.Meas) : Prop :=
  ∀ (p : O.Prep) (t : O.Trans) (x : O.Outcome), O.prob p t m₁ x = O.prob p t m₂ x

/-- A transformation `t` is operationally invertible with respect to the theory (`main.tex:335-336`)
if there exists `tInv` whose concatenations with `t` are operationally indistinguishable from
`idTrans`. -/
@[expose] def IsOpInvertible (O : OperationalCircuitTheory) (t : O.Trans) : Prop :=
  ∃ tInv : O.Trans,
    O.TransEquiv (O.compTrans tInv t) O.idTrans ∧
    O.TransEquiv (O.compTrans t tInv) O.idTrans

theorem prepEquiv_refl (O : OperationalCircuitTheory) (p : O.Prep) : O.PrepEquiv p p :=
  fun t m x => (rfl : O.prob p t m x = O.prob p t m x)

theorem transEquiv_refl (O : OperationalCircuitTheory) (t : O.Trans) : O.TransEquiv t t :=
  fun p tPre tPost m x => (rfl : O.prob p (O.compTrans tPost (O.compTrans t tPre)) m x = _)

theorem measEquiv_refl (O : OperationalCircuitTheory) (m : O.Meas) : O.MeasEquiv m m :=
  fun p t x => (rfl : O.prob p t m x = O.prob p t m x)

end OperationalCircuitTheory

/-- An **ontological model** of an operational circuit theory `O` on a measurable ontic state
space `Λ` (`main.tex:221-237`), where the outcome space carries its discrete σ-algebra `⊤`.
Preparations are probability measures `μ(· | P)`, transformations are compositional Markov
kernels `τ(· | ·, T)`, and measurements are Markov kernels `ξ(· | ·, M)` reproducing Eq. (2). -/
structure OntologicalModel (O : OperationalCircuitTheory) (Λ : Type) [MeasurableSpace Λ] where
  /-- Preparation probability distribution `μ(· | P)` on `Λ`. -/
  prep : O.Prep → Measure Λ
  /-- Each preparation defines a probability measure (`∫ dλ μ(λ | P) = 1`). -/
  [isProb_prep : ∀ p, IsProbabilityMeasure (prep p)]
  /-- Transformation stochastic map `τ(· | ·, T)` on `Λ`. -/
  trans : O.Trans → Kernel Λ Λ
  /-- Each transformation is a Markov kernel. -/
  [isMarkov_trans : ∀ t, IsMarkovKernel (trans t)]
  /-- Sequential composition of transformations matches kernel composition. -/
  comp_trans : ∀ t₂ t₁, trans (O.compTrans t₂ t₁) = (trans t₂) ∘ₖ (trans t₁)
  /-- Measurement response kernel `ξ(· | ·, M)` into the discrete outcome space. -/
  meas : O.Meas → @Kernel Λ O.Outcome _ ⊤
  /-- Each measurement response is normalized (`∑_x ξ(x | λ, M) = 1`). -/
  [isMarkov_meas : ∀ m, @IsMarkovKernel Λ O.Outcome _ ⊤ (meas m)]
  /-- Eq. (2) (`main.tex:232-234`): the ontological model reproduces all operational
  probabilities. -/
  reproduces : ∀ (p : O.Prep) (t : O.Trans) (m : O.Meas) (x : O.Outcome),
    @Measure.bind Λ O.Outcome _ ⊤ ((prep p).bind (trans t)) (meas m) {x} = O.prob p t m x

scoped instance instIsProbPrep {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) (p : O.Prep) : IsProbabilityMeasure (M.prep p) :=
  M.isProb_prep p

scoped instance instIsMarkovTrans {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) (t : O.Trans) : IsMarkovKernel (M.trans t) :=
  M.isMarkov_trans t

scoped instance instIsMarkovMeas {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) (m : O.Meas) : @IsMarkovKernel Λ O.Outcome _ ⊤ (M.meas m) :=
  M.isMarkov_meas m

namespace OntologicalModel

/-- Explicit iterated-integral form of Eq. (2) (`main.tex:232-234`):
`p(x | P, T, M) = ∫ dλ ∫ dλ' ξ(x | λ', M) dτ(λ' | λ, T) dμ(λ | P)`. -/
theorem reproduces_lintegral {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) (p : O.Prep) (t : O.Trans) (m : O.Meas) (x : O.Outcome) :
    ∫⁻ l, (∫⁻ l', M.meas m l' {x} ∂M.trans t l) ∂M.prep p = O.prob p t m x := by
  let _ : MeasurableSpace O.Outcome := ⊤
  have hmeas : MeasurableSet ({x} : Set O.Outcome) := trivial
  have h1 := M.reproduces p t m x
  rw [Measure.bind_apply hmeas (M.meas m).measurable.aemeasurable] at h1
  rw [Measure.lintegral_bind (M.trans t).measurable.aemeasurable
    ((M.meas m).measurable_coe hmeas).aemeasurable] at h1
  exact h1

/-- An ontological model is **unital** if the identity transformation acts as `Kernel.id`. -/
@[expose] def IsUnital {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  M.trans O.idTrans = Kernel.id

/-- A Markov kernel `κ : Kernel Λ Λ` is **deterministic** if every ontic state `l` maps to a
Dirac point mass `Measure.dirac (f l)` for some measurable function `f : Λ → Λ`. -/
@[expose] def IsDeterministicKernel {Λ : Type*} [MeasurableSpace Λ] (κ : Kernel Λ Λ) : Prop :=
  ∃ f : Λ → Λ, Measurable f ∧ ∀ l, κ l = Measure.dirac (f l)

/-- A Markov kernel `κ : Kernel Λ Λ` is **bijectively deterministic** if it acts via a
measurable equivalence `e : Λ ≃ᵐ Λ`. -/
@[expose] def IsBijectiveDeterministicKernel {Λ : Type*} [MeasurableSpace Λ]
    (κ : Kernel Λ Λ) : Prop :=
  ∃ e : Λ ≃ᵐ Λ, ∀ l, κ l = Measure.dirac (e l)

/-- Preparation noncontextuality (`main.tex:277`): operational equivalence of preparations holds
if and only if they receive identical ontic distributions. -/
@[expose] def IsPrepNoncontextual {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  ∀ p₁ p₂ : O.Prep, O.PrepEquiv p₁ p₂ ↔ M.prep p₁ = M.prep p₂

/-- Transformation noncontextuality (`main.tex:282`): operational equivalence of circuit segments
in all surrounding contexts holds if and only if they receive identical stochastic maps. -/
@[expose] def IsTransNoncontextual {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  ∀ t₁ t₂ : O.Trans, O.TransEquiv t₁ t₂ ↔ M.trans t₁ = M.trans t₂

/-- Measurement noncontextuality (`main.tex:285`): operational equivalence of measurements holds
if and only if they receive identical response kernels. -/
@[expose] def IsMeasNoncontextual {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  ∀ m₁ m₂ : O.Meas, O.MeasEquiv m₁ m₂ ↔ M.meas m₁ = M.meas m₂

/-- A noncontextual ontological model (NCOM, `main.tex:288-289`) is an ontological model that is
preparation, transformation, and measurement noncontextual. -/
@[expose] def IsNCOM {O : OperationalCircuitTheory} {Λ : Type} [MeasurableSpace Λ]
    (M : OntologicalModel O Λ) : Prop :=
  M.IsPrepNoncontextual ∧ M.IsTransNoncontextual ∧ M.IsMeasNoncontextual

end OntologicalModel

/-- **Definition 1** (`main.tex:288-289`): an operational circuit instance is ontologically
noncontextual if and only if it admits a noncontextual ontological model (NCOM). -/
@[expose] def IsOntologicallyNoncontextual (O : OperationalCircuitTheory) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (M : OntologicalModel O Λ), M.IsNCOM

/-- **Unital Definition 1**: admits a unital NCOM on a measurable space with measurable singletons
(the minimal standing condition under which the repaired Lemma holds). -/
@[expose] def IsUnitalOntologicallyNoncontextual (O : OperationalCircuitTheory) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (_ : MeasurableSingletonClass Λ)
    (M : OntologicalModel O Λ), M.IsNCOM ∧ M.IsUnital

/-! ### Concrete operational quantum circuit theories and Definition 2 -/

/-- The operational theory of `n`-qubit quantum circuits over a gate set `B`
(`main.tex:192-215`): computational-basis preparations `Fin n → Bool`, circuits `C.IsOver B`
under sequential concatenation, and computational-basis subset measurements `SubsetMeas n`. -/
@[expose] noncomputable def quantumCircuitTheory (n : ℕ) (B : Set (Σ k, Gate k)) :
    OperationalCircuitTheory where
  Prep := Fin n → Bool
  Trans := { C : Circuit n // C.IsOver B }
  Meas := SubsetMeas n
  Outcome := List Bool
  idTrans := ⟨[], fun _ h => False.elim (List.not_mem_nil h)⟩
  compTrans C₂ C₁ := ⟨C₁.1 ++ C₂.1, fun g hg => by
    rcases List.mem_append.mp hg with h1 | h2
    · exact C₁.2 g h1
    · exact C₂.2 g h2⟩
  comp_id C := Subtype.ext (List.append_nil C.1)
  id_comp C := Subtype.ext (List.nil_append C.1)
  comp_assoc C₃ C₂ C₁ := Subtype.ext (List.append_assoc C₁.1 C₂.1 C₃.1).symm
  prob x C M := M.outcomePMF (PureState.evolve C.1.matrix (PureState.ofKet x))

/-- Sequential composition in `quantumCircuitTheory` appends the underlying gate lists. -/
@[simp] theorem quantumCircuitTheory_compTrans_val {n : ℕ} {B : Set (Σ k, Gate k)}
    (C₂ C₁ : (quantumCircuitTheory n B).Trans) :
    ((quantumCircuitTheory n B).compTrans C₂ C₁).1 = C₁.1 ++ C₂.1 := rfl

/-- The full `n`-qubit quantum circuit theory with arbitrary pure-state preparations, all
quantum circuits `Circuit n`, and all computational-basis subset measurements `SubsetMeas n`. -/
@[expose] noncomputable def fullQuantumCircuitTheory (n : ℕ) : OperationalCircuitTheory where
  Prep := PureState n
  Trans := Circuit n
  Meas := SubsetMeas n
  Outcome := List Bool
  idTrans := []
  compTrans C₂ C₁ := C₁ ++ C₂
  comp_id C := List.append_nil C
  id_comp C := List.nil_append C
  comp_assoc C₃ C₂ C₁ := (List.append_assoc C₁ C₂ C₃).symm
  prob ρ C M := M.outcomePMF (PureState.evolve C.matrix ρ)

/-- The canonical gate set `{H, NOT, CNOT, Toffoli}` used by `Cslib.Quantum.UniformCircuitFamily`.
Note that every gate in this set is self-inverse (hence invertible in the circuit monoid). -/
@[expose] noncomputable def uniformGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- The 1- and 2-qubit Clifford/reversible gate subset `{H, NOT, CNOT}` (all gates act on at most
two qubits, matching `main.tex:196`). -/
@[expose] noncomputable def twoQubitGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩}

@[simp] theorem mem_twoQubitGateSet_hadamard :
    (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ∈ twoQubitGateSet := Or.inl rfl

@[simp] theorem mem_twoQubitGateSet_not :
    (⟨1, Gate.not⟩ : Σ k, Gate k) ∈ twoQubitGateSet := Or.inr (Or.inl rfl)

@[simp] theorem mem_twoQubitGateSet_cnot :
    (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ twoQubitGateSet := Or.inr (Or.inr rfl)

/-- The operational circuit theory at input size `n` associated to a
`Cslib.Quantum.UniformCircuitFamily`, with register width `F.width n` and gate set
`uniformGateSet`. -/
@[expose] noncomputable def uniformFamilyCircuitTheory (F : UniformCircuitFamily) (n : ℕ) :
    OperationalCircuitTheory :=
  quantumCircuitTheory (F.width n) uniformGateSet

/-- **Definition 2** (`main.tex:292-293`): a quantum computation algorithm `F`
(`Cslib.Quantum.UniformCircuitFamily`) is ontologically noncontextual if and only if there exists
a constant `N` such that every circuit instance of size `n > N` admits an NCOM. -/
@[expose] def IsOntologicallyNoncontextualAlgorithm (F : UniformCircuitFamily) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → IsOntologicallyNoncontextual (uniformFamilyCircuitTheory F n)

/-- **Literal Main Theorem statement** (`main.tex:308-310`): a separation between
`Cslib.Complexity.BQP` and `Cslib.Complexity.BPP` implies that every `UniformCircuitFamily`
efficiently solving a problem `A ∈ BQP enc \ BPP enc` is ontologically contextual (i.e., not
ontologically noncontextual under Definition 2). -/
@[expose] def MainClaim {α : Type} (enc : α ↪ List Bool) : Prop :=
  BQP enc ≠ BPP enc →
    ∀ A : Set α, A ∈ BQP enc → A ∉ BPP enc →
      ∀ F : UniformCircuitFamily,
        (∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
          (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3)) →
        ¬ IsOntologicallyNoncontextualAlgorithm F

end Papers.arxiv_2112_00024
