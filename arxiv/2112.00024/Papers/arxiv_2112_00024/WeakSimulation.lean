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

public import Papers.arxiv_2112_00024.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact Classical Weak Simulation on Factorized Ontic Spaces (`arXiv:2112.00024`)

While `BeltramettiBugajski` and `FactorizationDisproof` show that broad noncontextuality
(Definitions 1–2, `main.tex:288-293`) does not imply the ontic product-space factorization
`Λ_QCS = ∏_i Λ^{(i)} × ∏_{i<j} Λ_nl^{(ij)}` claimed in `main.tex:348-366`, the classical
weak-simulation algorithm of Steps 1.a–4 (`main.tex:367-403`) **is** mathematically sound once
this locally factorized deterministic ontic structure is assumed directly as an explicit
hypothesis (covering reversible, stabilizer, and Wigner-positive models as discussed in
`main.tex:437-447`).

This module formalizes:

1. `FactorizedOnticState n Λ₁ Λ₂`: the `O(n^2)` product ontic space
   `(∏_{i < n} Λ₁) × (∏_{i < j} Λ₂)` of `main.tex:362`.
2. `LocalFactorizedModel n Λ₁ Λ₂`: Steps 1.a–4 (`initPMF`, `extendZero`, `stepGate`, `runCircuit`,
   `readoutPMF`, `simulatePMF`, `toOntologicalModel`) and the exact weak-simulation theorem
   `LocalFactorizedModel.weakSimulation_exact` (`main.tex:402`).
3. Polynomial-time array, bit-slicing, and finite-table primitives (`readBitsNat`, `listSetNat`,
   `pairFlatIdx`, `computableInPolyTime_of_bounded_nat_param`) used by `ClassicalSimulation` to
   establish `Cslib.Complexity.BPP` membership.

## Main definitions

* `Papers.arxiv_2112_00024.FactorizedOnticState`
* `Papers.arxiv_2112_00024.LocalFactorizedModel`

## Main results

* `Papers.arxiv_2112_00024.LocalFactorizedModel.weakSimulation_exact`
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum Turing.MultiTapeTM MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Product Ontic Space and Exact Weak Simulation (Steps 1.a–4, `main.tex:367-403`) -/

/-- The locally factorized ontic state space
`Λ_QCS = (∏_{i < n} Λ₁) × (∏_{i < j} Λ₂)` of `main.tex:362`, pairing each qubit's local ontic
state with one nonlocal coordinate per unordered qubit pair `{i, j}` (`i < j`). -/
@[ext]
structure FactorizedOnticState (n : ℕ) (Λ₁ Λ₂ : Type*) where
  /-- Single-qubit local ontic coordinates `λ^{(i)} ∈ Λ^{(i)}`. -/
  localState : Fin n → Λ₁
  /-- Pairwise nonlocal ontic coordinates `λ_nl^{(ij)} ∈ Λ_nl^{(ij)}` for `i < j`. -/
  pairState : {p : Fin n × Fin n // p.1 < p.2} → Λ₂

/-- Independent product of finite-support probability mass functions (`main.tex:368, 380`). -/
noncomputable def piPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun f => ∏ i : ι, p i (f i), by
    have hsum : ∑ f : ∀ i, α i, ∏ i : ι, p i (f i) = 1 := by
      rw [← Fintype.prod_sum]
      have h1 : ∀ i : ι, ∑ a : α i, p i a = 1 := fun i => by
        simpa only [tsum_fintype] using (p i).tsum_coe
      simp [h1]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem piPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i) :
    piPMF p f = ∏ i : ι, p i (f i) := by
  rfl

/-- Canonical ordered pair index `{i, j}` (`i < j`) for two distinct wires `i ≠ j`. -/
def orderedPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : {p : Fin n × Fin n // p.1 < p.2} :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

/-- A locally factorized deterministic ontological model on `FactorizedOnticState n Λ₁ Λ₂` for
1- and 2-qubit quantum circuits (`main.tex:367-403`). -/
structure LocalFactorizedModel (n : ℕ) (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] where
  /-- Zero/unpopulated value for pairwise nonlocal subspaces (`main.tex:388`). -/
  pairZero : Λ₂
  /-- Single-qubit initial ontic distribution `μ₀^{(i)}(λ^{(i)} | i₀^{(i)})` (`main.tex:368`). -/
  initDist : Bool → PMF Λ₁
  /-- Deterministic single-qubit update `π^{(i)}(λ^{(i)}, U^{(i)})` (`main.tex:381, 390`). -/
  update1 : Gate 1 → Λ₁ → Λ₁
  /-- Deterministic two-qubit update `π^{(jk)}(λ^{(j)}, λ^{(k)}, λ_nl^{(jk)}, U^{(jk)})`
  (`main.tex:381, 392-394`). -/
  update2 : Gate 2 → Λ₁ × Λ₁ × Λ₂ → Λ₁ × Λ₁ × Λ₂
  /-- Single-qubit measurement readout `ξ^{(i)}(x_i | λ^{(i)})` (`main.tex:380, 400`). -/
  readout : Λ₁ → PMF Bool

namespace LocalFactorizedModel

variable {n : ℕ} {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂]

/-- Step 1.a (`main.tex:386`): sample `λ₀ ∈ ∏_i Λ^{(i)}` independently per qubit. -/
noncomputable def initPMF (M : LocalFactorizedModel n Λ₁ Λ₂) (x₀ : Fin n → Bool) :
    PMF (Fin n → Λ₁) :=
  piPMF fun i => M.initDist (x₀ i)

/-- Step 1.b (`main.tex:388`): extend `λ₀` to `Λ_QCS` by padding pairwise nonlocal subspaces with
`M.pairZero`. -/
def extendZero (M : LocalFactorizedModel n Λ₁ Λ₂) (loc : Fin n → Λ₁) :
    FactorizedOnticState n Λ₁ Λ₂ :=
  ⟨loc, fun _ => M.pairZero⟩

/-- Steps 2.a–2.b (`main.tex:390-394`): deterministic coordinate update for a single- or two-qubit
placed gate. -/
noncomputable def stepGate (M : LocalFactorizedModel n Λ₁ Λ₂) (s : FactorizedOnticState n Λ₁ Λ₂)
    (g : PlacedGate n) : FactorizedOnticState n Λ₁ Λ₂ :=
  if h1 : g.arity = 1 then
    let i : Fin n := g.wires ⟨0, by omega⟩
    let U : Gate 1 := h1 ▸ g.gate
    ⟨Function.update s.localState i (M.update1 U (s.localState i)), s.pairState⟩
  else if h2 : g.arity = 2 then
    let w0 : Fin n := g.wires ⟨0, by omega⟩
    let w1 : Fin n := g.wires ⟨1, by omega⟩
    let hne : w0 ≠ w1 := g.wires.injective.ne (by simp [Fin.ext_iff])
    let p := orderedPair w0 w1 hne
    let U : Gate 2 := h2 ▸ g.gate
    let out := M.update2 U (s.localState w0, s.localState w1, s.pairState p)
    ⟨Function.update (Function.update s.localState w0 out.1) w1 out.2.1,
      Function.update s.pairState p out.2.2⟩
  else s

/-- Steps 2.c–3 (`main.tex:396-398`): fold `stepGate` across the circuit gates in execution
order. -/
noncomputable def runCircuit (M : LocalFactorizedModel n Λ₁ Λ₂) (C : Circuit n)
    (s : FactorizedOnticState n Λ₁ Λ₂) : FactorizedOnticState n Λ₁ Λ₂ :=
  C.foldl M.stepGate s

theorem runCircuit_append (M : LocalFactorizedModel n Λ₁ Λ₂) (C₁ C₂ : Circuit n)
    (s : FactorizedOnticState n Λ₁ Λ₂) :
    M.runCircuit (C₁ ++ C₂) s = M.runCircuit C₂ (M.runCircuit C₁ s) :=
  show (C₁ ++ C₂).foldl M.stepGate s = _ from List.foldl_append

/-- Step 4 (`main.tex:380, 400`): factorized readout distribution on the measured subset `meas`
depending only on the local projection `λ_D`. -/
noncomputable def readoutPMF (M : LocalFactorizedModel n Λ₁ Λ₂) (meas : SubsetMeas n)
    (loc : Fin n → Λ₁) : PMF (List Bool) :=
  (piPMF fun r : Fin meas.numQubits => M.readout (loc (meas.wires r))).map List.ofFn

/-- Exact classical sampling distribution of Steps 1.a–4 (`main.tex:385-402`). -/
noncomputable def simulatePMF (M : LocalFactorizedModel n Λ₁ Λ₂) (C : Circuit n)
    (x₀ : Fin n → Bool) (meas : SubsetMeas n) : PMF (List Bool) :=
  (M.initPMF x₀).bind fun loc₀ =>
    M.readoutPMF meas (M.runCircuit C (M.extendZero loc₀)).localState

/-- The `OntologicalModel` on `(FactorizedOnticState n Λ₁ Λ₂, ⊤)` induced by `M` for any gate set
`B` (`main.tex:368-402`), assuming `M`'s simulation reproduces Eq. (1). -/
noncomputable def toOntologicalModel (M : LocalFactorizedModel n Λ₁ Λ₂)
    (B : Set (Σ k, Gate k))
    (hrep : ∀ (x₀ : Fin n → Bool) (C : (quantumCircuitTheory n B).Trans) (meas : SubsetMeas n)
      (y : List Bool), M.simulatePMF C.1 x₀ meas y = (quantumCircuitTheory n B).prob x₀ C meas y) :
    @OntologicalModel (quantumCircuitTheory n B) (FactorizedOnticState n Λ₁ Λ₂) ⊤ :=
  let _ : MeasurableSpace (FactorizedOnticState n Λ₁ Λ₂) := ⊤
  let _ : MeasurableSpace (List Bool) := ⊤
  { prep := fun x₀ => ((M.initPMF x₀).map M.extendZero).toMeasure
    isProb_prep := fun _ => inferInstance
    trans := fun C =>
      @Kernel.deterministic (FactorizedOnticState n Λ₁ Λ₂) (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤
        (M.runCircuit C.1) (fun _ _ => trivial)
    isMarkov_trans := fun C => ⟨fun s => by
      have hm : @Measurable (FactorizedOnticState n Λ₁ Λ₂) (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤
          (M.runCircuit C.1) := fun _ _ => trivial
      rw [@Kernel.deterministic_apply (FactorizedOnticState n Λ₁ Λ₂)
        (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤ _ hm s]
      infer_instance⟩
    comp_trans := fun C₂ C₁ => by
      ext s t ht
      have hm1 : @Measurable _ _ ⊤ ⊤ (M.runCircuit C₁.1) := fun _ _ => trivial
      have hm2 : @Measurable _ _ ⊤ ⊤ (M.runCircuit C₂.1) := fun _ _ => trivial
      have hm12 : @Measurable _ _ ⊤ ⊤ (M.runCircuit (C₁.1 ++ C₂.1)) := fun _ _ => trivial
      change (@Kernel.deterministic _ _ ⊤ ⊤ (M.runCircuit (C₁.1 ++ C₂.1)) hm12 s) t = _
      rw [Kernel.comp_apply' _ _ _ ht,
        @Kernel.deterministic_apply _ _ ⊤ ⊤ _ hm12 s,
        @Kernel.deterministic_apply _ _ ⊤ ⊤ _ hm1 s,
        @lintegral_dirac' _ ⊤ _ _ (fun _ _ => trivial),
        @Kernel.deterministic_apply _ _ ⊤ ⊤ _ hm2 _,
        M.runCircuit_append]
    meas := fun meas =>
      @Kernel.mk (FactorizedOnticState n Λ₁ Λ₂) (List Bool) ⊤ ⊤
        (fun s => (M.readoutPMF meas s.localState).toMeasure) (fun _ _ => trivial)
    isMarkov_meas := fun meas => ⟨fun s => by
      change @IsProbabilityMeasure (List Bool) ⊤
        (@PMF.toMeasure (List Bool) ⊤ (M.readoutPMF meas s.localState))
      infer_instance⟩
    reproduces := fun (x₀ : Fin n → Bool) (C : (quantumCircuitTheory n B).Trans)
        (meas : SubsetMeas n) (y : List Bool) => by
      have hmeas : @MeasurableSet (List Bool) ⊤ {y} := trivial
      have hmC : @Measurable (FactorizedOnticState n Λ₁ Λ₂) (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤
          (M.runCircuit C.1) := fun _ _ => trivial
      let kT : @Kernel (FactorizedOnticState n Λ₁ Λ₂) (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤ :=
        @Kernel.deterministic _ _ ⊤ ⊤ (M.runCircuit C.1) hmC
      let kM : @Kernel (FactorizedOnticState n Λ₁ Λ₂) (List Bool) ⊤ ⊤ :=
        @Kernel.mk _ _ ⊤ ⊤ (fun s => (M.readoutPMF meas s.localState).toMeasure)
          (fun _ _ => trivial)
      have hbind : ((@PMF.toMeasure _ ⊤ ((M.initPMF x₀).map M.extendZero)).bind kT |>.bind kM) {y} =
          M.simulatePMF C.1 x₀ meas y := by
        rw [Measure.bind_apply hmeas kM.measurable.aemeasurable,
          Measure.lintegral_bind kT.measurable.aemeasurable
            (kM.measurable_coe hmeas).aemeasurable,
          PMF.lintegral_toMeasure _ _]
        · have hstep : ∀ s : FactorizedOnticState n Λ₁ Λ₂,
              ∫⁻ s', (kM s') {y} ∂kT s = M.readoutPMF meas (M.runCircuit C.1 s).localState y :=
            fun s => by
              have hdir : kT s = Measure.dirac (M.runCircuit C.1 s) :=
                @Kernel.deterministic_apply _ _ ⊤ ⊤ _ hmC s
              rw [hdir, @lintegral_dirac' _ ⊤ _ _ (fun _ _ => trivial)]
              change (M.readoutPMF meas (M.runCircuit C.1 s).localState).toMeasure {y} = _
              rw [PMF.toMeasure_apply_singleton _ _ hmeas]
          simp_rw [hstep]
          rw [← PMF.bind_apply, PMF.bind_map]
          rfl
        · exact fun _ _ => trivial
      exact hbind.trans (hrep x₀ C meas y) }

/-- **Exact Weak-Simulation Theorem (`main.tex:385-403`)**:
if a locally factorized ontological model on `Λ_QCS` reproduces the circuit probabilities of
`quantumCircuitTheory n B` (Eq. 2 = Eq. 1), then the Steps 1.a–4 classical sampling algorithm
`M.simulatePMF` reproduces the exact quantum marginal distribution
`SubsetMeas.circuitMarginalProb` (Eq. 1) for every circuit `C` over `B`, input `x₀`, subset
measurement `meas`, and outcome `y`. -/
theorem weakSimulation_exact (M : LocalFactorizedModel n Λ₁ Λ₂) (B : Set (Σ k, Gate k))
    (Omod : @OntologicalModel (quantumCircuitTheory n B) (FactorizedOnticState n Λ₁ Λ₂) ⊤)
    (hprep : ∀ x₀,
      @OntologicalModel.prep _ _ ⊤ Omod x₀ = @PMF.toMeasure _ ⊤ ((M.initPMF x₀).map M.extendZero))
    (htrans : ∀ C s,
      @OntologicalModel.trans _ _ ⊤ Omod C s = @Measure.dirac _ ⊤ (M.runCircuit C.1 s))
    (hmeas : ∀ meas s,
      @OntologicalModel.meas _ _ ⊤ Omod meas s =
        @PMF.toMeasure _ ⊤ (M.readoutPMF meas s.localState))
    (C : Circuit n) (hC : C.IsOver B) (x₀ : Fin n → Bool) (meas : SubsetMeas n) (y : List Bool) :
    M.simulatePMF C x₀ meas y = ENNReal.ofReal (SubsetMeas.circuitMarginalProb C x₀ meas y) := by
  let _ : MeasurableSpace (FactorizedOnticState n Λ₁ Λ₂) := ⊤
  let _ : MeasurableSpace (List Bool) := ⊤
  let x₀T : (quantumCircuitTheory n B).Prep := x₀
  let Ct : (quantumCircuitTheory n B).Trans := ⟨C, hC⟩
  let measT : (quantumCircuitTheory n B).Meas := meas
  let yT : (quantumCircuitTheory n B).Outcome := y
  have hsing : @MeasurableSet (List Bool) ⊤ {y} := trivial
  have hprob_eq : meas.outcomeProb (PureState.evolve C.matrix (PureState.ofKet x₀)) y =
      SubsetMeas.circuitMarginalProb C x₀ meas y := by
    apply Complex.ofReal_injective
    rw [SubsetMeas.outcomeProb_eq_trace, SubsetMeas.circuitMarginalProb_eq_trace]
    congr 2
    rw [PureState.evolve_ofKet, PureState.val_ofUnit]
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.conjTranspose_apply, unitaryEquiv_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hq : (quantumCircuitTheory n B).prob x₀T Ct measT yT =
      ENNReal.ofReal (SubsetMeas.circuitMarginalProb C x₀ meas y) := by
    change meas.outcomePMF (PureState.evolve C.matrix (PureState.ofKet x₀)) y = _
    rw [SubsetMeas.outcomePMF_apply, hprob_eq]
  rw [← hq, ← Omod.reproduces x₀T Ct measT yT, hprep x₀T]
  let kT : @Kernel (FactorizedOnticState n Λ₁ Λ₂) (FactorizedOnticState n Λ₁ Λ₂) ⊤ ⊤ :=
    Omod.trans Ct
  let kM : @Kernel (FactorizedOnticState n Λ₁ Λ₂) (List Bool) ⊤ ⊤ := Omod.meas measT
  change M.simulatePMF C x₀ meas y =
    (((M.initPMF x₀).map M.extendZero).toMeasure.bind kT |>.bind kM) {y}
  rw [Measure.bind_apply hsing kM.measurable.aemeasurable,
    Measure.lintegral_bind kT.measurable.aemeasurable (kM.measurable_coe hsing).aemeasurable,
    PMF.lintegral_toMeasure _ _]
  · have hinner : ∀ s : FactorizedOnticState n Λ₁ Λ₂,
        ∫⁻ s', (kM s') {y} ∂kT s = M.readoutPMF meas (M.runCircuit C s).localState y := fun s => by
      rw [show kT s = Measure.dirac (M.runCircuit C s) from htrans Ct s,
        @lintegral_dirac' _ ⊤ _ _ (fun _ _ => trivial),
        show kM (M.runCircuit C s) =
          (M.readoutPMF meas (M.runCircuit C s).localState).toMeasure from hmeas measT _,
        PMF.toMeasure_apply_singleton _ _ hsing]
    simp_rw [hinner]
    rw [← PMF.bind_apply, PMF.bind_map]
    rfl
  · exact fun _ _ => trivial

end LocalFactorizedModel

/-! ### Bit-Slicing, Array Update, and Finite-Table Polynomial-Time Helpers -/

private lemma list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma list_getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Decode `b` bits starting at offset `start` of `bits` into a natural number `< 2 ^ b`. -/
def readBitsNat (bits : List Bool) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 2 * readBitsNat bits start b + (bits.getD (start + b) false).toNat

/-- Canonical encoding of a `b`-bit function `Fin b → Bool` into `ℕ` (`< 2 ^ b`). -/
def finBitsToNat : {b : ℕ} → (Fin b → Bool) → ℕ
  | 0, _ => 0
  | b + 1, f => 2 * finBitsToNat (fun j : Fin b => f j.castSucc) + (f (Fin.last b)).toNat

/-- Decode a natural number `< 2 ^ b` back to `Fin b → Bool`. -/
def natToFinBits : (b : ℕ) → ℕ → (Fin b → Bool)
  | 0, _ => fun j => Fin.elim0 j
  | b + 1, m =>
    fun j =>
      if h : j.1 < b then natToFinBits b (m / 2) ⟨j.1, h⟩
      else decide (m % 2 = 1)

theorem readBitsNat_lt (bits : List Bool) (start : ℕ) :
    ∀ b : ℕ, readBitsNat bits start b < 2 ^ b
  | 0 => by simp [readBitsNat]
  | b + 1 => by
    have ih := readBitsNat_lt bits start b
    have hb := Bool.toNat_le (bits.getD (start + b) false)
    simp only [readBitsNat, pow_succ']
    omega

theorem readBitsNat_eq_finBitsToNat (bits : List Bool) (start : ℕ) :
    ∀ b : ℕ, readBitsNat bits start b =
      finBitsToNat (fun j : Fin b => bits.getD (start + j.1) false)
  | 0 => rfl
  | b + 1 => by
    simp only [readBitsNat, finBitsToNat, Fin.val_castSucc, Fin.val_last]
    rw [readBitsNat_eq_finBitsToNat bits start b]

theorem natToFinBits_finBitsToNat :
    ∀ {b : ℕ} (f : Fin b → Bool), natToFinBits b (finBitsToNat f) = f
  | 0, _ => funext fun j => Fin.elim0 j
  | b + 1, f => by
    funext j
    simp only [natToFinBits, finBitsToNat]
    have hdiv : (2 * finBitsToNat (fun i : Fin b => f i.castSucc) + (f (Fin.last b)).toNat) / 2 =
        finBitsToNat (fun i : Fin b => f i.castSucc) := by
      cases f (Fin.last b) <;> simp
      omega
    have hmod : (2 * finBitsToNat (fun i : Fin b => f i.castSucc) + (f (Fin.last b)).toNat) % 2 =
        (f (Fin.last b)).toNat := by
      cases f (Fin.last b) <;> simp
    split_ifs with h
    · rw [hdiv, natToFinBits_finBitsToNat (fun i : Fin b => f i.castSucc)]
      rfl
    · have hj : j = Fin.last b := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hj
      simp only [hmod]
      cases f (Fin.last b) <;> decide

theorem computableInPolyTime_readBitsNat :
    ∀ b : ℕ, ComputableInPolyTime (fun p : List Bool × ℕ => readBitsNat p.1 p.2 b)
      (encPair encBits encUnary) encUnary
  | 0 => ComputableInPolyTime.const 0
  | b + 1 => by
    have ih := computableInPolyTime_readBitsNat b
    have hidx : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 + b)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encBits encUnary)
        (ComputableInPolyTime.const b)
    have hbit : ComputableInPolyTime (fun p : List Bool × ℕ =>
        (p.1.getD (p.2 + b) false).toNat) (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.bool_toUnary.comp
        (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
          hidx false)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ih) hbit

/-- Any function of `(par, n)` that is constant in `n` for `n ≥ M` and polynomial-time in `par`
for each fixed `n < M` is jointly polynomial-time in `(par, n)` (with `n` in unary). -/
theorem computableInPolyTime_of_bounded_nat_param {π β : Type}
    (encP : π ↪ List Bool) (encB : β ↪ List Bool)
    (M : ℕ) (f : π → ℕ → β) (default : π → β)
    (hdef : ComputableInPolyTime default encP encB)
    (hval : ∀ i < M, ComputableInPolyTime (fun p => f p i) encP encB)
    (hhi : ∀ p, ∀ n ≥ M, f p n = default p) :
    ComputableInPolyTime (fun x : π × ℕ => f x.1 x.2) (encPair encP encUnary) encB := by
  induction M generalizing f with
  | zero =>
    have heq : (fun x : π × ℕ => f x.1 x.2) = fun x => default x.1 :=
      funext fun x => hhi x.1 x.2 (Nat.zero_le _)
    rw [heq]
    exact hdef.comp (ComputableInPolyTime.fst encP encUnary)
  | succ m ih =>
    let f' : π → ℕ → β := fun p n => if n < m then f p n else default p
    have hf' : ComputableInPolyTime (fun x : π × ℕ => f' x.1 x.2) (encPair encP encUnary) encB :=
      ih f' (fun i hi => by
        have heq : (fun p => f' p i) = fun p => f p i := funext fun p => by simp [f', hi]
        rw [heq]
        exact hval i (Nat.lt_succ_of_lt hi))
        (fun p n hn => by simp [f', Nat.not_lt.mpr hn])
    have hcur : ComputableInPolyTime (fun x : π × ℕ => f x.1 m) (encPair encP encUnary) encB :=
      (hval m (Nat.lt_succ_self m)).comp (ComputableInPolyTime.fst encP encUnary)
    have hcond : ComputableInPolyTime (fun x : π × ℕ => x.2 == m)
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encP encUnary)
        (ComputableInPolyTime.const m)
    have hite := ComputableInPolyTime.ite' hcond hcur hf'
    have heq : (fun x : π × ℕ => if (x.2 == m) = true then f x.1 m else f' x.1 x.2) =
        fun x => f x.1 x.2 := by
      funext ⟨p, n⟩
      by_cases hnm : n = m
      · subst hnm; simp
      · simp only [beq_iff_eq, hnm, ↓reduceIte, f']
        by_cases hlt : n < m
        · simp [hlt]
        · have hge : n ≥ m + 1 := by omega
          simp [hlt, hhi p n hge]
    simpa only [heq] using hite

/-- Any function `f : ℕ → β` that is constant for `n ≥ M` is polynomial-time on `encUnary`. -/
theorem computableInPolyTime_of_bounded_nat {β : Type} (encB : β ↪ List Bool)
    (M : ℕ) (f : ℕ → β) (default : β) (hhi : ∀ n ≥ M, f n = default) :
    ComputableInPolyTime f encUnary encB :=
  (computableInPolyTime_of_bounded_nat_param encBool encB M (fun _ => f) (fun _ => default)
    (ComputableInPolyTime.const default) (fun i _ => ComputableInPolyTime.const (f i))
    (fun _ n hn => hhi n hn)).comp
    ((ComputableInPolyTime.const false).prod ComputableInPolyTime.id')

/-- Polynomial-time index update on a `List ℕ` using `take` / `cons` / `drop`. -/
def listSetNat (l : List ℕ) (idx val : ℕ) : List ℕ :=
  if idx < l.length then l.take idx ++ val :: l.drop (idx + 1) else l

theorem listSetNat_length (l : List ℕ) (idx val : ℕ) :
    (listSetNat l idx val).length = l.length := by
  unfold listSetNat
  split_ifs with h
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  · rfl

theorem listSetNat_mem_lt {l : List ℕ} {idx val k : ℕ}
    (hl : ∀ v ∈ l, v < k) (hv : val < k) :
    ∀ v ∈ listSetNat l idx val, v < k := by
  unfold listSetNat
  split_ifs with h
  · intro v hv'
    simp only [List.mem_append, List.mem_cons] at hv'
    rcases hv' with h1 | rfl | h2
    · exact hl v (List.mem_of_mem_take h1)
    · exact hv
    · exact hl v (List.mem_of_mem_drop h2)
  · exact hl

theorem listSetNat_getD (l : List ℕ) (idx val j d : ℕ) (hidx : idx < l.length) :
    (listSetNat l idx val).getD j d = if j = idx then val else l.getD j d := by
  unfold listSetNat
  simp only [hidx, ↓reduceIte]
  have hlen : (l.take idx ++ val :: l.drop (idx + 1)).length = l.length := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  by_cases hj : j < l.length
  · rw [list_getD_of_lt _ _ _ (by omega), list_getD_of_lt _ _ _ hj]
    have htk : (l.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    by_cases hlt : j < idx
    · rw [List.getElem_append_left (by omega), List.getElem_take]
      simp only [show j ≠ idx by omega, ↓reduceIte]
    · by_cases heq : j = idx
      · subst heq
        rw [List.getElem_append_right (by omega)]
        simp only [htk, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      · rw [List.getElem_append_right (by omega)]
        have hpos : j - (l.take idx).length = (j - idx - 1) + 1 := by omega
        simp only [hpos, heq, ↓reduceIte, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        omega
  · rw [list_getD_of_ge _ _ _ (by omega), list_getD_of_ge _ _ _ (by omega)]
    simp only [show j ≠ idx by omega, ↓reduceIte]

theorem computableInPolyTime_listSetNat {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {idx val : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime (fun x => listSetNat (l x) (idx x) (val x)) encIn (encList encUnary) := by
  unfold listSetNat
  have hcond : ComputableInPolyTime (fun x => decide (idx x < (l x).length)) encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hidx.prod
      ((ComputableInPolyTime.length_list encUnary).comp hl))
  have htk : ComputableInPolyTime (fun x => (l x).take (idx x)) encIn (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput hl hidx
  have hdr : ComputableInPolyTime (fun x => (l x).drop (idx x + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.listDropWithInput hl
      (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))
  have hcons : ComputableInPolyTime (fun x => val x :: (l x).drop (idx x + 1))
      encIn (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hval.prod hdr)
  have happ : ComputableInPolyTime
      (fun x => (l x).take (idx x) ++ val x :: (l x).drop (idx x + 1))
      encIn (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp (htk.prod hcons)
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcond happ hl

/-- Flat index `min i j * w + max i j` for an unordered wire pair `{i, j}` in `[0, w)`. -/
def pairFlatIdx (w i j : ℕ) : ℕ :=
  min i j * w + max i j

theorem pairFlatIdx_lt {w i j : ℕ} (hi : i < w) (hj : j < w) :
    pairFlatIdx w i j < w * w := by
  unfold pairFlatIdx
  have hmin : min i j < w := lt_of_le_of_lt (min_le_left i j) hi
  have hmax : max i j < w := max_lt hi hj
  nlinarith

theorem pairFlatIdx_symm (w i j : ℕ) : pairFlatIdx w i j = pairFlatIdx w j i := by
  simp only [pairFlatIdx, min_comm, max_comm]

theorem pairFlatIdx_eq_iff {w i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < w) (hj₁ : j₁ < w) (hi₂ : i₂ < w) (hj₂ : j₂ < w) :
    pairFlatIdx w i₁ j₁ = pairFlatIdx w i₂ j₂ ↔
      min i₁ j₁ = min i₂ j₂ ∧ max i₁ j₁ = max i₂ j₂ := by
  unfold pairFlatIdx
  have hm1 : max i₁ j₁ < w := max_lt hi₁ hj₁
  have hm2 : max i₂ j₂ < w := max_lt hi₂ hj₂
  constructor
  · intro h
    have hq : min i₁ j₁ = min i₂ j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : min i₁ j₁ + 1 ≤ min i₂ j₂ := hlt
        have hmul : (min i₁ j₁ + 1) * w ≤ min i₂ j₂ * w := Nat.mul_le_mul_right w hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · have hle : min i₂ j₂ + 1 ≤ min i₁ j₁ := hgt
        have hmul : (min i₂ j₂ + 1) * w ≤ min i₁ j₁ * w := Nat.mul_le_mul_right w hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
    have hr : max i₁ j₁ = max i₂ j₂ := by nlinarith
    exact ⟨hq, hr⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem orderedPair_flatIdx {w : ℕ} (i j : Fin w) (hij : i ≠ j) :
    pairFlatIdx w (orderedPair i j hij).1.1.1 (orderedPair i j hij).1.2.1 =
      pairFlatIdx w i.1 j.1 := by
  unfold orderedPair
  split_ifs with h
  · rfl
  · exact pairFlatIdx_symm w j.1 i.1

theorem computableInPolyTime_pairFlatIdx {γ : Type} {encIn : γ ↪ List Bool}
    {w i j : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => pairFlatIdx (w x) (i x) (j x)) encIn encUnary := by
  unfold pairFlatIdx
  have hmin : ComputableInPolyTime (fun x => min (i x) (j x)) encIn encUnary :=
    ComputableInPolyTime.unary_min.comp (hi.prod hj)
  have hmax : ComputableInPolyTime (fun x => max (i x) (j x)) encIn encUnary :=
    ComputableInPolyTime.unary_max.comp (hi.prod hj)
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hmin hw) hmax

end Papers.arxiv_2112_00024
