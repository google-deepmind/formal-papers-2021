module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Echo State Networks and Filters

This module formalizes the foundational definitions of Sections 2 and 3 of
*Using Echo State Networks to Approximate Value Functions for Control* (`arXiv:2102.06258v2`):
causal time-invariant (CTI) filters and functionals, the CTI filter–functional bijection,
reservoir systems, Echo State Networks (ESNs) with componentwise ReLU activation, the Echo
State Property (ESP) under both the causal (`x_k = F(x_{k-1}, z_k)`) and delayed
(`x_{k+1} = F(x_k, z_k)`) indexing conventions, admissible input processes, the random weight
initialisation construction (Procedure 1), the past σ-algebra, and stationary / ergodic
two-sided processes.

## Main declarations

- `IsCausalFilter`, `IsTimeInvariantFilter`, `IsCTIFilter`, `IsCausalFunctional`,
  `IsStrictlyCausalFunctional`: filter and functional causality and time-invariance predicates.
- `ctiFilterEquivCausalFunctional`: bijection between CTI filters and causal functionals.
- `ReservoirSystem`, `ESNParams`, `reluVec`, `HasCausalESP`, `HasDelayedESP`: reservoir
  systems, ReLU ESNs, and the Echo State Property.
- `causalReservoirFilter`, `causalReservoirFunctional`, `esnFunctional`,
  `esnOutputFunctional`: induced filter and functionals under ESP.
- `IsAdmissibleProcess`, `SupportedInSet`: admissibility and compact-support
  assumptions on two-sided input processes.
- `shiftMatrix`, `inputEmbedMatrix`, `barA`, `barC`, `barZeta`, `procA`, `procC`, `procZeta`,
  `procWeightMeasure`: explicit block matrices and uniform random weight distribution of
  Procedure 1.
- `pastSigmaAlgebra`, `IsStationaryProcess`, `IsErgodicProcess`: past filtration σ-algebra,
  stationarity, and ergodicity for bi-infinite processes.

## Source correspondence

- `main.tex:343-346`: CTI filters, time shift `T`, functionals, and their bijection.
- `main.tex:348-363` (``): Definition 2.1 (`ReservoirSystem`,
  `HasDelayedESP` indexing) and Remark 2.2 (`ESNParams`).
- `main.tex:367-369` (Definition 2.3, Echo State Property): `HasDelayedESP`, `HasCausalESP`,
  and `hasCausalESP_iff_hasDelayedESP`.
- `main.tex:376-379`: Definition 2.4 (`esnFunctional`, `esnOutputFunctional`).
- `main.tex:384-391` (``): Definition 2.5 (admissible input process).
- `main.tex:396-473` (``): Procedure 1 (random ESN initialisation).
- `main.tex:496-506`: Definitions 3.1 and 3.2 (stationary and stationary ergodic processes).

## Formalization notes

See `Papers/arxiv_2102_06258/README.md` (`## Formalization Notes`) for full details on the
indexing convention of Definition 2.1 (`x_{k+1} = F(x_k, z_k)` vs. the causal convention
`x_k = F(x_{k-1}, z_k)` used in Gonon–Grigoryeva–Ortega 2020 and Procedure 1). Both
`HasCausalESP` and `HasDelayedESP` are defined here so that both the repaired statements and the
counterexample can be formalized.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

/-! ### Sequence spaces, shift operator, and CTI filters/functionals -/

/-- Bi-infinite sequence space `(ℝ^d)^ℤ` equipped with the Euclidean `L²` norm on each fiber. -/
abbrev SeqSpace (d : ℕ) : Type := ℤ → EuclideanSpace ℝ (Fin d)

/-- The canonical forward time-shift homeomorphism `T(z)_k = z_{k+1}` on `(ℝ^d)^ℤ`. -/
noncomputable def timeShift (d : ℕ) : SeqSpace d ≃ₜ SeqSpace d :=
  Dynamics.twoSidedShift (EuclideanSpace ℝ (Fin d))

/-- Definitional equation for `timeShift`. -/
theorem timeShift_def (d : ℕ) :
    timeShift d = Dynamics.twoSidedShift (EuclideanSpace ℝ (Fin d)) := by rfl

@[simp]
lemma timeShift_apply (d : ℕ) (z : SeqSpace d) (k : ℤ) :
    timeShift d z k = z (k + 1) := by
  rw [timeShift_def]
  exact Dynamics.twoSidedShift_apply z k

@[simp]
lemma timeShift_symm_apply (d : ℕ) (z : SeqSpace d) (k : ℤ) :
    (timeShift d).symm z k = z (k - 1) := by
  rw [timeShift_def]
  exact Dynamics.twoSidedShift_symm_apply z k

@[simp]
lemma timeShift_zpow_apply (d : ℕ) (m : ℤ) (z : SeqSpace d) (k : ℤ) :
    ((timeShift d ^ m) z) k = z (k + m) := by
  rw [timeShift_def]
  exact Dynamics.twoSidedShift_zpow_apply m z k

@[simp]
lemma timeShift_iterate_apply (d : ℕ) (m : ℕ) (z : SeqSpace d) (k : ℤ) :
    (⇑(timeShift d))^[m] z k = z (k + m) := by
  rw [timeShift_def]
  exact Dynamics.twoSidedShift_iterate_apply m z k

/-- A filter `U : (ℝ^d)^ℤ → (ℝ^n)^ℤ` is causal if `U(z)_t` depends only on `(z_s)_{s ≤ t}`. -/
def IsCausalFilter {d n : ℕ} (U : SeqSpace d → SeqSpace n) : Prop :=
  ∀ (t : ℤ) (z y : SeqSpace d), (∀ k : ℤ, k ≤ t → z k = y k) → U z t = U y t

/-- Definitional equation for `IsCausalFilter`. -/
theorem isCausalFilter_def {d n : ℕ} (U : SeqSpace d → SeqSpace n) :
    IsCausalFilter U =
      (∀ (t : ℤ) (z y : SeqSpace d), (∀ k : ℤ, k ≤ t → z k = y k) → U z t = U y t) := by rfl

lemma isCausalFilter_iff {d n : ℕ} {U : SeqSpace d → SeqSpace n} :
    IsCausalFilter U ↔
      ∀ (t : ℤ) (z y : SeqSpace d), (∀ k : ℤ, k ≤ t → z k = y k) → U z t = U y t := by
  exact Iff.rfl

/-- A filter `U : (ℝ^d)^ℤ → (ℝ^n)^ℤ` is time-invariant if it commutes with `timeShift`. -/
def IsTimeInvariantFilter {d n : ℕ} (U : SeqSpace d → SeqSpace n) : Prop :=
  ∀ z : SeqSpace d, U (timeShift d z) = timeShift n (U z)

/-- Definitional equation for `IsTimeInvariantFilter`. -/
theorem isTimeInvariantFilter_def {d n : ℕ} (U : SeqSpace d → SeqSpace n) :
    IsTimeInvariantFilter U =
      (∀ z : SeqSpace d, U (timeShift d z) = timeShift n (U z)) := by rfl

lemma isTimeInvariantFilter_iff {d n : ℕ} {U : SeqSpace d → SeqSpace n} :
    IsTimeInvariantFilter U ↔
      ∀ z : SeqSpace d, U (timeShift d z) = timeShift n (U z) := by
  exact Iff.rfl

/-- A filter is causal and time-invariant (CTI) if it is both causal and time-invariant. -/
def IsCTIFilter {d n : ℕ} (U : SeqSpace d → SeqSpace n) : Prop :=
  IsCausalFilter U ∧ IsTimeInvariantFilter U

/-- Definitional equation for `IsCTIFilter`. -/
theorem isCTIFilter_def {d n : ℕ} (U : SeqSpace d → SeqSpace n) :
    IsCTIFilter U = (IsCausalFilter U ∧ IsTimeInvariantFilter U) := by rfl

lemma isCTIFilter_iff {d n : ℕ} {U : SeqSpace d → SeqSpace n} :
    IsCTIFilter U ↔ IsCausalFilter U ∧ IsTimeInvariantFilter U := by exact Iff.rfl

/-- A functional `H : (ℝ^d)^ℤ → E` is causal if `H(z)` depends only on `(z_k)_{k ≤ 0}`. -/
def IsCausalFunctional {d : ℕ} {E : Type*} (H : SeqSpace d → E) : Prop :=
  ∀ z y : SeqSpace d, (∀ k : ℤ, k ≤ 0 → z k = y k) → H z = H y

/-- Definitional equation for `IsCausalFunctional`. -/
theorem isCausalFunctional_def {d : ℕ} {E : Type*} (H : SeqSpace d → E) :
    IsCausalFunctional H =
      (∀ z y : SeqSpace d, (∀ k : ℤ, k ≤ 0 → z k = y k) → H z = H y) := by rfl

lemma isCausalFunctional_iff {d : ℕ} {E : Type*} {H : SeqSpace d → E} :
    IsCausalFunctional H ↔
      ∀ z y : SeqSpace d, (∀ k : ℤ, k ≤ 0 → z k = y k) → H z = H y := by exact Iff.rfl

/-- A functional `H : (ℝ^d)^ℤ → E` is strictly causal if `H(z)` depends only on `(z_k)_{k < 0}`. -/
def IsStrictlyCausalFunctional {d : ℕ} {E : Type*} (H : SeqSpace d → E) : Prop :=
  ∀ z y : SeqSpace d, (∀ k : ℤ, k < 0 → z k = y k) → H z = H y

/-- Definitional equation for `IsStrictlyCausalFunctional`. -/
theorem isStrictlyCausalFunctional_def {d : ℕ} {E : Type*} (H : SeqSpace d → E) :
    IsStrictlyCausalFunctional H =
      (∀ z y : SeqSpace d, (∀ k : ℤ, k < 0 → z k = y k) → H z = H y) := by rfl

lemma isStrictlyCausalFunctional_iff {d : ℕ} {E : Type*} {H : SeqSpace d → E} :
    IsStrictlyCausalFunctional H ↔
      ∀ z y : SeqSpace d, (∀ k : ℤ, k < 0 → z k = y k) → H z = H y := by exact Iff.rfl

/-- Every strictly causal functional is causal. -/
theorem IsStrictlyCausalFunctional.isCausalFunctional {d : ℕ} {E : Type*} {H : SeqSpace d → E}
    (hH : IsStrictlyCausalFunctional H) : IsCausalFunctional H :=
  fun z y hzy ↦ hH z y fun k hk ↦ hzy k hk.le

/-- Any time-invariant filter commutes with all integer powers of `timeShift`. -/
theorem IsTimeInvariantFilter.comm_zpow {d n : ℕ} {U : SeqSpace d → SeqSpace n}
    (hU : IsTimeInvariantFilter U) (m : ℤ) (z : SeqSpace d) :
    U ((timeShift d ^ m) z) = (timeShift n ^ m) (U z) := by
  have hcomm : ∀ z, U (timeShift d z) = timeShift n (U z) := hU
  have hsymm : ∀ z, U ((timeShift d)⁻¹ z) = (timeShift n)⁻¹ (U z) := by
    intro z
    apply (timeShift n).injective
    have h1 : (timeShift n) ((timeShift n)⁻¹ (U z)) = U z := (timeShift n).apply_symm_apply _
    have h2 : (timeShift d) ((timeShift d)⁻¹ z) = z := (timeShift d).apply_symm_apply _
    rw [h1, ← hcomm, h2]
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Homeomorph.mul_apply,
      hcomm, ih, zpow_add, zpow_one, Homeomorph.mul_apply]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
      Homeomorph.mul_apply, hsymm, ih, zpow_add, zpow_neg_one, Homeomorph.mul_apply]

/-- Filter induced by a functional `H` via `U(z)_k = H(T^k z)`. -/
noncomputable def filterOfFunctional {d n : ℕ}
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) : SeqSpace d → SeqSpace n :=
  fun z k ↦ H ((timeShift d ^ k) z)

/-- Definitional equation for `filterOfFunctional`. -/
theorem filterOfFunctional_def {d n : ℕ}
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) :
    filterOfFunctional H = fun z k ↦ H ((timeShift d ^ k) z) := by rfl

@[simp]
lemma filterOfFunctional_apply {d n : ℕ}
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (z : SeqSpace d) (k : ℤ) :
    filterOfFunctional H z k = H ((timeShift d ^ k) z) := by rfl

/-- Functional induced by a filter `U` via `H(z) = U(z)_0`. -/
def functionalOfFilter {d n : ℕ}
    (U : SeqSpace d → SeqSpace n) : SeqSpace d → EuclideanSpace ℝ (Fin n) :=
  fun z ↦ U z 0

/-- Definitional equation for `functionalOfFilter`. -/
theorem functionalOfFilter_def {d n : ℕ} (U : SeqSpace d → SeqSpace n) :
    functionalOfFilter U = fun z ↦ U z 0 := by rfl

@[simp]
lemma functionalOfFilter_apply {d n : ℕ} (U : SeqSpace d → SeqSpace n) (z : SeqSpace d) :
    functionalOfFilter U z = U z 0 := by rfl

/-- The filter induced by a causal functional is CTI. -/
theorem isCTIFilter_filterOfFunctional {d n : ℕ}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : IsCausalFunctional H) :
    IsCTIFilter (filterOfFunctional H) := by
  refine ⟨?_, ?_⟩
  · intro t z y hzy
    simp only [filterOfFunctional_apply]
    apply hH
    intro k hk
    simp only [timeShift_zpow_apply]
    exact hzy (k + t) (by omega)
  · intro z
    ext k i
    simp only [filterOfFunctional_apply, timeShift_apply]
    have hpow : (timeShift d ^ k) (timeShift d z) = (timeShift d ^ (k + 1)) z := by
      rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    rw [hpow]

/-- The functional induced by a CTI filter is causal. -/
theorem isCausalFunctional_functionalOfFilter {d n : ℕ}
    {U : SeqSpace d → SeqSpace n} (hU : IsCTIFilter U) :
    IsCausalFunctional (functionalOfFilter U) :=
  fun z y hzy ↦ hU.1 0 z y hzy

/-- Bijection between CTI filters and causal functionals (`main.tex:345`,
Grigoryeva–Ortega 2019). -/
noncomputable def ctiFilterEquivCausalFunctional (d n : ℕ) :
    {U : SeqSpace d → SeqSpace n // IsCTIFilter U} ≃
      {H : SeqSpace d → EuclideanSpace ℝ (Fin n) // IsCausalFunctional H} where
  toFun U := ⟨functionalOfFilter U.1, isCausalFunctional_functionalOfFilter U.2⟩
  invFun H := ⟨filterOfFunctional H.1, isCTIFilter_filterOfFunctional H.2⟩
  left_inv U := by
    ext z k i
    simp only [filterOfFunctional_apply, functionalOfFilter_apply]
    have h := congr_arg (fun w : SeqSpace n ↦ w 0 i) (U.2.2.comm_zpow k z)
    simpa [timeShift_zpow_apply] using h
  right_inv H := by
    ext z i
    simp [functionalOfFilter_apply, filterOfFunctional_apply]

@[simp]
lemma ctiFilterEquivCausalFunctional_apply {d n : ℕ}
    (U : {U : SeqSpace d → SeqSpace n // IsCTIFilter U}) :
    (ctiFilterEquivCausalFunctional d n U).1 = functionalOfFilter U.1 := by rfl

@[simp]
lemma ctiFilterEquivCausalFunctional_symm_apply {d n : ℕ}
    (H : {H : SeqSpace d → EuclideanSpace ℝ (Fin n) // IsCausalFunctional H}) :
    ((ctiFilterEquivCausalFunctional d n).symm H).1 = filterOfFunctional H.1 := by rfl

/-! ### Reservoir systems, Echo State Networks, and the Echo State Property -/

/-- Componentwise ReLU activation on `EuclideanSpace ℝ (Fin n)`, built from `Real.relu`. -/
def reluVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.relu (x i))

/-- Definitional equation for `reluVec`. -/
theorem reluVec_def {n : ℕ} :
    (reluVec (n := n)) = fun x ↦ WithLp.toLp 2 (fun i ↦ Real.relu (x i)) := by rfl

@[simp]
lemma reluVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reluVec x i = Real.relu (x i) := by rfl

/-- Exact splitting identity `reluVec x - reluVec (-x) = x`. -/
@[simp]
lemma reluVec_sub_reluVec_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    reluVec x - reluVec (-x) = x := by
  ext i
  simp [Real.relu_sub_relu_neg]

/-- `reluVec` is 1-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_reluVec (n : ℕ) : LipschitzWith 1 (reluVec (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h1 : dist (Real.relu (x i)) (Real.relu (y i)) ≤ dist (x i) (y i) := by
    simpa using Real.lipschitzWith_relu.dist_le_mul (x i) (y i)
  exact pow_le_pow_left₀ dist_nonneg h1 2

/-- `reluVec` is continuous. -/
theorem continuous_reluVec (n : ℕ) : Continuous (reluVec (n := n)) :=
  (lipschitzWith_reluVec n).continuous

/-- A discrete-time reservoir system `(F, h)` (Definition 2.1, `main.tex:348-355`). -/
@[ext]
structure ReservoirSystem (n d s : ℕ) where
  /-- State update map `F : ℝ^n × ℝ^d → ℝ^n`. -/
  update : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)
  /-- Readout map `h : ℝ^n → ℝ^s`. -/
  readout : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s)

/-- Internal parameters `(A, C, ζ)` of an Echo State Network (Remark 2.2, `main.tex:356-363`). -/
@[ext]
structure ESNParams (n d : ℕ) where
  /-- Reservoir weight matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input weight matrix `C ∈ ℝ^{n × d}`. -/
  C : Matrix (Fin n) (Fin d) ℝ
  /-- Bias vector `ζ ∈ ℝ^n`. -/
  zeta : EuclideanSpace ℝ (Fin n)

/-- The ReLU ESN state update `F(x, z) = σ(A x + C z + ζ)`. -/
noncomputable def ESNParams.update {n d : ℕ} (p : ESNParams n d)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  reluVec (WithLp.toLp 2 (p.A *ᵥ x.ofLp + p.C *ᵥ z.ofLp) + p.zeta)

/-- Definitional equation for `ESNParams.update`. -/
theorem ESNParams.update_def {n d : ℕ} (p : ESNParams n d) :
    p.update = fun x z ↦
      reluVec (WithLp.toLp 2 (p.A *ᵥ x.ofLp + p.C *ᵥ z.ofLp) + p.zeta) := by rfl

@[simp]
lemma ESNParams.update_apply {n d : ℕ} (p : ESNParams n d)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    p.update x z i = Real.relu ((p.A *ᵥ x.ofLp) i + (p.C *ᵥ z.ofLp) i + p.zeta i) := by rfl

/-- The reservoir system attached to ESN parameters `(A, C, ζ)` and linear readout `W ∈ ℝ^n`. -/
noncomputable def ESNParams.toReservoirSystem {n d : ℕ} (p : ESNParams n d)
    (W : EuclideanSpace ℝ (Fin n)) : ReservoirSystem n d 1 where
  update := p.update
  readout := fun x ↦ WithLp.toLp 2 (fun _ ↦ inner ℝ W x)

@[simp]
lemma ESNParams.toReservoirSystem_update {n d : ℕ} (p : ESNParams n d)
    (W : EuclideanSpace ℝ (Fin n)) :
    (p.toReservoirSystem W).update = p.update := by rfl

/-- Causal Echo State Property (Definition 2.3, `main.tex:367-369`, under the
Gonon–Grigoryeva–Ortega 2020 causal indexing): for every input sequence `z ∈ (ℝ^d)^ℤ` there is a
unique state sequence `x ∈ (ℝ^n)^ℤ` solving `x_k = F(x_{k-1}, z_k)`. Equivalent to
`HasDelayedESP F` by `hasCausalESP_iff_hasDelayedESP`. -/
def HasCausalESP {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x k = F (x (k - 1)) (z k)

/-- Definitional equation for `HasCausalESP`. -/
theorem hasCausalESP_def {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    HasCausalESP F =
      (∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x k = F (x (k - 1)) (z k)) := by rfl

lemma hasCausalESP_iff {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    HasCausalESP F ↔
      ∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x k = F (x (k - 1)) (z k) := by
  exact Iff.rfl

/-- Echo State Property (Definition 2.3, `main.tex:367-369`, using the delayed indexing of
Definition 2.1, `main.tex:351`): for every `z ∈ (ℝ^d)^ℤ` there is a unique `x ∈ (ℝ^n)^ℤ` solving
`x_{k+1} = F(x_k, z_k)`. Equivalent to `HasCausalESP F` by `hasCausalESP_iff_hasDelayedESP`. -/
def HasDelayedESP {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x (k + 1) = F (x k) (z k)

/-- Definitional equation for `HasDelayedESP`. -/
theorem hasDelayedESP_def {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    HasDelayedESP F =
      (∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x (k + 1) = F (x k) (z k)) := by rfl

lemma hasDelayedESP_iff {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    HasDelayedESP F ↔
      ∀ z : SeqSpace d, ∃! x : SeqSpace n, ∀ k : ℤ, x (k + 1) = F (x k) (z k) := by
  exact Iff.rfl

/-- Causal ESP and delayed ESP (Definition 2.3, `main.tex:367-369`) are equivalent (related by
shifting the input by one step). -/
theorem hasCausalESP_iff_hasDelayedESP {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    HasCausalESP F ↔ HasDelayedESP F := by
  constructor
  · intro h z
    obtain ⟨x, hx, huniq⟩ := h ((timeShift d).symm z)
    refine ⟨x, ?_, ?_⟩
    · intro k
      have hk := hx (k + 1)
      simpa [add_sub_cancel_right] using hk
    · intro y hy
      apply huniq
      intro k
      have hk := hy (k - 1)
      simpa [sub_add_cancel] using hk
  · intro h z
    obtain ⟨x, hx, huniq⟩ := h (timeShift d z)
    refine ⟨x, ?_, ?_⟩
    · intro k
      have hk := hx (k - 1)
      simpa [sub_add_cancel] using hk
    · intro y hy
      apply huniq
      intro k
      have hk := hy (k + 1)
      simpa [add_sub_cancel_right] using hk

/-- Unique reservoir filter associated to a state update `F` with `HasCausalESP F`. -/
noncomputable def causalReservoirFilter {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) (z : SeqSpace d) : SeqSpace n :=
  (hESP z).choose

/-- Specification of `causalReservoirFilter`: it solves `x_k = F(x_{k-1}, z_k)`. -/
theorem causalReservoirFilter_spec {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) (z : SeqSpace d) (k : ℤ) :
    causalReservoirFilter hESP z k = F (causalReservoirFilter hESP z (k - 1)) (z k) :=
  (hESP z).choose_spec.1 k

/-- Uniqueness of `causalReservoirFilter`. -/
theorem causalReservoirFilter_unique {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) {z : SeqSpace d} {x : SeqSpace n}
    (hx : ∀ k : ℤ, x k = F (x (k - 1)) (z k)) :
    x = causalReservoirFilter hESP z :=
  (hESP z).choose_spec.2 x hx

/-- The causal reservoir filter is always time-invariant. -/
theorem isTimeInvariantFilter_causalReservoirFilter {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) :
    IsTimeInvariantFilter (causalReservoirFilter hESP) := by
  intro z
  symm
  apply causalReservoirFilter_unique hESP
  intro k
  have hk := causalReservoirFilter_spec hESP z (k + 1)
  simpa [timeShift_apply, add_sub_right_comm] using hk

/-- Unique reservoir functional `H(z) = x_0` associated to `F` with `HasCausalESP F`. -/
noncomputable def causalReservoirFunctional {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) : SeqSpace d → EuclideanSpace ℝ (Fin n) :=
  functionalOfFilter (causalReservoirFilter hESP)

/-- Definitional equation for `causalReservoirFunctional`. -/
theorem causalReservoirFunctional_def {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) :
    causalReservoirFunctional hESP = functionalOfFilter (causalReservoirFilter hESP) := by rfl

@[simp]
lemma causalReservoirFunctional_apply {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) (z : SeqSpace d) :
    causalReservoirFunctional hESP z = causalReservoirFilter hESP z 0 := by rfl

/-- Unique delayed reservoir filter solving `x_{k+1} = F(x_k, z_k)`. -/
noncomputable def delayedReservoirFilter {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasDelayedESP F) (z : SeqSpace d) : SeqSpace n :=
  (hESP z).choose

/-- Specification of `delayedReservoirFilter`. -/
theorem delayedReservoirFilter_spec {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasDelayedESP F) (z : SeqSpace d) (k : ℤ) :
    delayedReservoirFilter hESP z (k + 1) = F (delayedReservoirFilter hESP z k) (z k) :=
  (hESP z).choose_spec.1 k

/-- Uniqueness of `delayedReservoirFilter`. -/
theorem delayedReservoirFilter_unique {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasDelayedESP F) {z : SeqSpace d} {x : SeqSpace n}
    (hx : ∀ k : ℤ, x (k + 1) = F (x k) (z k)) :
    x = delayedReservoirFilter hESP z :=
  (hESP z).choose_spec.2 x hx

/-- The delayed reservoir filter equals the causal filter applied to `T⁻¹ z`. -/
theorem delayedReservoirFilter_eq_causal {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasCausalESP F) (z : SeqSpace d) :
    delayedReservoirFilter (hasCausalESP_iff_hasDelayedESP.mp hESP) z =
      causalReservoirFilter hESP ((timeShift d).symm z) := by
  symm
  apply delayedReservoirFilter_unique
  intro k
  have hk := causalReservoirFilter_spec hESP ((timeShift d).symm z) (k + 1)
  simpa [timeShift_symm_apply, add_sub_cancel_right] using hk

/-- Unique delayed reservoir functional `H_delayed(z) = x_0`. -/
noncomputable def delayedReservoirFunctional {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasDelayedESP F) : SeqSpace d → EuclideanSpace ℝ (Fin n) :=
  functionalOfFilter (delayedReservoirFilter hESP)

@[simp]
lemma delayedReservoirFunctional_apply {n d : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hESP : HasDelayedESP F) (z : SeqSpace d) :
    delayedReservoirFunctional hESP z = delayedReservoirFilter hESP z 0 := by rfl

/-- ESN reservoir functional `H^{A,C,ζ}` (Definition 2.4, `main.tex:376-379`). -/
noncomputable def esnFunctional {n d : ℕ} (p : ESNParams n d)
    (hESP : HasCausalESP p.update) : SeqSpace d → EuclideanSpace ℝ (Fin n) :=
  causalReservoirFunctional hESP

/-- Definitional equation for `esnFunctional`. -/
theorem esnFunctional_def {n d : ℕ} (p : ESNParams n d) (hESP : HasCausalESP p.update) :
    esnFunctional p hESP = causalReservoirFunctional hESP := by rfl

/-- ESN linear output functional `H^{A,C,ζ}_W(z) = Wᵀ H^{A,C,ζ}(z)` (Definition 2.4). -/
noncomputable def esnOutputFunctional {n d : ℕ} (p : ESNParams n d)
    (hESP : HasCausalESP p.update) (W : EuclideanSpace ℝ (Fin n)) (z : SeqSpace d) : ℝ :=
  inner ℝ W (esnFunctional p hESP z)

/-- Definitional equation for `esnOutputFunctional`. -/
theorem esnOutputFunctional_def {n d : ℕ} (p : ESNParams n d)
    (hESP : HasCausalESP p.update) (W : EuclideanSpace ℝ (Fin n)) :
    esnOutputFunctional p hESP W = fun z ↦ inner ℝ W (esnFunctional p hESP z) := by rfl

@[simp]
lemma esnOutputFunctional_apply {n d : ℕ} (p : ESNParams n d)
    (hESP : HasCausalESP p.update) (W : EuclideanSpace ℝ (Fin n)) (z : SeqSpace d) :
    esnOutputFunctional p hESP W z = inner ℝ W (esnFunctional p hESP z) := by rfl

/-! ### Finite past window vectors and admissible input processes -/

/-- Canonical index equivalence `(Fin (T₀ + 1) × Fin d) ≃ Fin (d * (T₀ + 1))` packing the
`(T₀ + 1)` past time lags `t = 0, 1, ..., T₀` contiguously in blocks of size `d`. -/
def windowEquiv (d T₀ : ℕ) : (Fin (T₀ + 1) × Fin d) ≃ Fin (d * (T₀ + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (T₀ + 1) d))

/-- Flattened past-window vector `(z_0, z_{-1}, ..., z_{-T₀}) ∈ ℝ^{d(T₀+1)}`. -/
def pastWindowVec (d T₀ : ℕ) (z : SeqSpace d) : EuclideanSpace ℝ (Fin (d * (T₀ + 1))) :=
  WithLp.toLp 2 (fun idx ↦ let p := (windowEquiv d T₀).symm idx; z (-(p.1 : ℤ)) p.2)

/-- Definitional equation for `pastWindowVec`. -/
theorem pastWindowVec_def (d T₀ : ℕ) :
    pastWindowVec d T₀ =
      fun z ↦ WithLp.toLp 2
        (fun idx ↦ let p := (windowEquiv d T₀).symm idx; z (-(p.1 : ℤ)) p.2) := by rfl

@[simp]
lemma pastWindowVec_apply_windowEquiv (d T₀ : ℕ) (z : SeqSpace d)
    (t : Fin (T₀ + 1)) (j : Fin d) :
    pastWindowVec d T₀ z (windowEquiv d T₀ (t, j)) = z (-(t : ℤ)) j := by
  simp [pastWindowVec]

/-- `pastWindowVec d T₀` is continuous on the product space `(ℝ^d)^ℤ`. -/
theorem continuous_pastWindowVec (d T₀ : ℕ) : Continuous (pastWindowVec d T₀) := by
  rw [pastWindowVec_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  have h1 : Continuous (fun z : SeqSpace d ↦ z (-(((windowEquiv d T₀).symm idx).1 : ℤ))) :=
    continuous_apply _
  have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v ((windowEquiv d T₀).symm idx).2) :=
    PiLp.continuous_apply 2 _ _
  exact h2.comp h1

/-- `pastWindowVec d T₀` is measurable. -/
theorem measurable_pastWindowVec (d T₀ : ℕ) : Measurable (pastWindowVec d T₀) :=
  (continuous_pastWindowVec d T₀).measurable

/-- An input process with law `μ` on `(ℝ^d)^ℤ` is admissible (Definition 2.5, `main.tex:384-391`)
if every finite window `(Z_{k-T}, ..., Z_k)` is uniformly `μ`-a.s. norm-bounded. -/
def IsAdmissibleProcess {d : ℕ} (μ : Measure (SeqSpace d)) : Prop :=
  ∀ T : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T ((timeShift d ^ k) z)‖ ≤ M

/-- Definitional equation for `IsAdmissibleProcess`. -/
theorem isAdmissibleProcess_def {d : ℕ} (μ : Measure (SeqSpace d)) :
    IsAdmissibleProcess μ =
      (∀ T : ℕ, ∃ M : ℝ, 0 < M ∧
        ∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T ((timeShift d ^ k) z)‖ ≤ M) := by rfl

lemma isAdmissibleProcess_iff {d : ℕ} {μ : Measure (SeqSpace d)} :
    IsAdmissibleProcess μ ↔
      ∀ T : ℕ, ∃ M : ℝ, 0 < M ∧
        ∀ k : ℤ, ∀ᵐ z ∂μ, ‖pastWindowVec d T ((timeShift d ^ k) z)‖ ≤ M := by exact Iff.rfl

/-- A process is supported on a subset `D ⊆ ℝ^d` if `Z_k ∈ D` almost surely for all `k`. -/
def SupportedInSet {d : ℕ} (μ : Measure (SeqSpace d)) (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : ℤ, ∀ᵐ z ∂μ, z k ∈ D

/-- Definitional equation for `SupportedInSet`. -/
theorem supportedInSet_def {d : ℕ} (μ : Measure (SeqSpace d))
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    SupportedInSet μ D = (∀ k : ℤ, ∀ᵐ z ∂μ, z k ∈ D) := by rfl

lemma supportedInSet_iff {d : ℕ} {μ : Measure (SeqSpace d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    SupportedInSet μ D ↔ ∀ k : ℤ, ∀ᵐ z ∂μ, z k ∈ D := by exact Iff.rfl

/-- Every process supported in a compact subset `D ⊆ ℝ^d` is admissible. -/
theorem isAdmissibleProcess_of_supportedIn_isCompact {d : ℕ} {μ : Measure (SeqSpace d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hsupp : SupportedInSet μ D) :
    IsAdmissibleProcess μ := by
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall 0
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  intro T
  refine ⟨Real.sqrt (T + 1) * max R 0 + 1, by positivity, fun k ↦ ?_⟩
  have hfin : ∀ᵐ z ∂μ, ∀ t : Fin (T + 1), z (k - (t : ℤ)) ∈ D := by
    rw [ae_all_iff]
    intro t
    exact hsupp (k - (t : ℤ))
  filter_upwards [hfin] with z hz
  have hsq : ‖pastWindowVec d T ((timeShift d ^ k) z)‖ ^ 2 ≤
      (T + 1 : ℝ) * (max R 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ idx : Fin (d * (T + 1)), ‖pastWindowVec d T ((timeShift d ^ k) z) idx‖ ^ 2 =
          ∑ t : Fin (T + 1), ∑ j : Fin d, ‖z (k - (t : ℤ)) j‖ ^ 2 := by
      rw [← (windowEquiv d T).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sub_eq_neg_add]
    rw [hsum]
    calc ∑ t : Fin (T + 1), ∑ j : Fin d, ‖z (k - (t : ℤ)) j‖ ^ 2
        = ∑ t : Fin (T + 1), ‖z (k - (t : ℤ))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun t _ ↦ (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ ∑ _t : Fin (T + 1), (max R 0) ^ 2 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hle : ‖z (k - (t : ℤ))‖ ≤ max R 0 := by
              have hmem : z (k - (t : ℤ)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
                hR (hz t)
              rw [Metric.mem_closedBall, dist_zero_right] at hmem
              exact hmem.trans (le_max_left R 0)
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (T + 1 : ℝ) * (max R 0) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnorm : ‖pastWindowVec d T ((timeShift d ^ k) z)‖ ≤ Real.sqrt (T + 1) * max R 0 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR_nonneg, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-! ### Procedure 1: block matrices and random weight distribution -/

/-- Half-reservoir dimension `d(T₀ + 1) + N` in Procedure 1 (`main.tex:431-470`). -/
abbrev halfDim (d N T₀ : ℕ) : ℕ := d * (T₀ + 1) + N

/-- Full reservoir dimension `2(d(T₀ + 1) + N)` in Procedure 1 (`main.tex:453-481`). -/
abbrev esnDim (d N T₀ : ℕ) : ℕ := 2 * halfDim d N T₀

/-- Block decomposition `Fin (d * (T₀ + 1)) ⊕ Fin N ≃ Fin (halfDim d N T₀)`. -/
def halfEquiv (d N T₀ : ℕ) : Fin (d * (T₀ + 1)) ⊕ Fin N ≃ Fin (halfDim d N T₀) :=
  finSumFinEquiv

/-- Sign-doubling decomposition `Fin m ⊕ Fin m ≃ Fin (2 * m)`. -/
def doubleEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

/-- The nilpotent delay-shift matrix `S` of size `d(T₀+1) × d(T₀+1)` in Procedure 1
(`main.tex:409-413`). -/
def shiftMatrix (d T₀ : ℕ) : Matrix (Fin (d * (T₀ + 1))) (Fin (d * (T₀ + 1))) ℝ :=
  Matrix.reindex (windowEquiv d T₀) (windowEquiv d T₀) <|
    Matrix.of fun r c ↦ if (r.1 : ℕ) = (c.1 : ℕ) + 1 ∧ r.2 = c.2 then (1 : ℝ) else 0

@[simp]
lemma shiftMatrix_apply_windowEquiv (d T₀ : ℕ) (r c : Fin (T₀ + 1) × Fin d) :
    shiftMatrix d T₀ (windowEquiv d T₀ r) (windowEquiv d T₀ c) =
      if (r.1 : ℕ) = (c.1 : ℕ) + 1 ∧ r.2 = c.2 then (1 : ℝ) else 0 := by
  simp [shiftMatrix]

/-- The input-injection matrix `c` of size `d(T₀+1) × d` in Procedure 1 (`main.tex:415-419`). -/
def inputEmbedMatrix (d T₀ : ℕ) : Matrix (Fin (d * (T₀ + 1))) (Fin d) ℝ :=
  Matrix.reindex (windowEquiv d T₀) (Equiv.refl _) <|
    Matrix.of fun r j ↦ if (r.1 : ℕ) = 0 ∧ r.2 = j then (1 : ℝ) else 0

@[simp]
lemma inputEmbedMatrix_apply_windowEquiv (d T₀ : ℕ) (r : Fin (T₀ + 1) × Fin d) (j : Fin d) :
    inputEmbedMatrix d T₀ (windowEquiv d T₀ r) j =
      if (r.1 : ℕ) = 0 ∧ r.2 = j then (1 : ℝ) else 0 := by
  simp [inputEmbedMatrix]

/-- The `N × d(T₀+1)` matrix `a` whose `i`-th row is `A_iᵀ` (`main.tex:423-429`). -/
def weightRowMatrix {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :
    Matrix (Fin N) (Fin (d * (T₀ + 1))) ℝ :=
  Matrix.of fun i j ↦ a i j

@[simp]
lemma weightRowMatrix_apply {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (i : Fin N) (j : Fin (d * (T₀ + 1))) :
    weightRowMatrix a i j = a i j := by rfl

/-- The half-block matrix `Ā` of Procedure 1 (`main.tex:431-435`). -/
def barA (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :
    Matrix (Fin (halfDim d N T₀)) (Fin (halfDim d N T₀)) ℝ :=
  Matrix.reindex (halfEquiv d N T₀) (halfEquiv d N T₀) <|
    Matrix.fromBlocks (shiftMatrix d T₀) 0 (weightRowMatrix a * shiftMatrix d T₀) 0

@[simp]
lemma barA_apply_inl_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin (d * (T₀ + 1))) :
    barA d N T₀ a (halfEquiv d N T₀ (Sum.inl p)) (halfEquiv d N T₀ (Sum.inl q)) =
      shiftMatrix d T₀ p q := by
  simp [barA]

@[simp]
lemma barA_apply_inl_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin (d * (T₀ + 1))) (q : Fin N) :
    barA d N T₀ a (halfEquiv d N T₀ (Sum.inl p)) (halfEquiv d N T₀ (Sum.inr q)) = 0 := by
  simp [barA]

@[simp]
lemma barA_apply_inr_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin N) (q : Fin (d * (T₀ + 1))) :
    barA d N T₀ a (halfEquiv d N T₀ (Sum.inr p)) (halfEquiv d N T₀ (Sum.inl q)) =
      (weightRowMatrix a * shiftMatrix d T₀) p q := by
  simp [barA]

@[simp]
lemma barA_apply_inr_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin N) :
    barA d N T₀ a (halfEquiv d N T₀ (Sum.inr p)) (halfEquiv d N T₀ (Sum.inr q)) = 0 := by
  simp [barA]

/-- The half-block input matrix `C̄` of Procedure 1 (`main.tex:437-441`). -/
def barC (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :
    Matrix (Fin (halfDim d N T₀)) (Fin d) ℝ :=
  Matrix.reindex (halfEquiv d N T₀) (Equiv.refl _) <|
    Matrix.of fun r j ↦
      Sum.elim (fun p ↦ inputEmbedMatrix d T₀ p j)
        (fun q ↦ (weightRowMatrix a * inputEmbedMatrix d T₀) q j) r

@[simp]
lemma barC_apply_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin (d * (T₀ + 1))) (j : Fin d) :
    barC d N T₀ a (halfEquiv d N T₀ (Sum.inl p)) j = inputEmbedMatrix d T₀ p j := by
  simp [barC]

@[simp]
lemma barC_apply_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (q : Fin N) (j : Fin d) :
    barC d N T₀ a (halfEquiv d N T₀ (Sum.inr q)) j =
      (weightRowMatrix a * inputEmbedMatrix d T₀) q j := by
  simp [barC]

/-- The half-block bias vector `ζ̄` of Procedure 1 (`main.tex:443-449`). -/
def barZeta (d N T₀ : ℕ) (ζ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (halfDim d N T₀)) :=
  WithLp.toLp 2 (fun r ↦ Sum.elim (fun _ ↦ (0 : ℝ)) ζ ((halfEquiv d N T₀).symm r))

@[simp]
lemma barZeta_apply_inl (d N T₀ : ℕ) (ζ : Fin N → ℝ) (p : Fin (d * (T₀ + 1))) :
    barZeta d N T₀ ζ (halfEquiv d N T₀ (Sum.inl p)) = 0 := by
  simp [barZeta]

@[simp]
lemma barZeta_apply_inr (d N T₀ : ℕ) (ζ : Fin N → ℝ) (q : Fin N) :
    barZeta d N T₀ ζ (halfEquiv d N T₀ (Sum.inr q)) = ζ q := by
  simp [barZeta]

/-- The full reservoir matrix `A` of Procedure 1 (`main.tex:453-457`). -/
def procA (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :
    Matrix (Fin (esnDim d N T₀)) (Fin (esnDim d N T₀)) ℝ :=
  Matrix.reindex (doubleEquiv (halfDim d N T₀)) (doubleEquiv (halfDim d N T₀)) <|
    Matrix.fromBlocks (barA d N T₀ a) (-(barA d N T₀ a)) (-(barA d N T₀ a)) (barA d N T₀ a)

@[simp]
lemma procA_apply_inl_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin (halfDim d N T₀)) :
    procA d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inl p))
      (doubleEquiv (halfDim d N T₀) (Sum.inl q)) = barA d N T₀ a p q := by
  simp [procA]

@[simp]
lemma procA_apply_inl_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin (halfDim d N T₀)) :
    procA d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inl p))
      (doubleEquiv (halfDim d N T₀) (Sum.inr q)) = -(barA d N T₀ a p q) := by
  simp [procA]

@[simp]
lemma procA_apply_inr_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin (halfDim d N T₀)) :
    procA d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inr p))
      (doubleEquiv (halfDim d N T₀) (Sum.inl q)) = -(barA d N T₀ a p q) := by
  simp [procA]

@[simp]
lemma procA_apply_inr_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p q : Fin (halfDim d N T₀)) :
    procA d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inr p))
      (doubleEquiv (halfDim d N T₀) (Sum.inr q)) = barA d N T₀ a p q := by
  simp [procA]

/-- The full input matrix `C` of Procedure 1 (`main.tex:459-463`). -/
def procC (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :
    Matrix (Fin (esnDim d N T₀)) (Fin d) ℝ :=
  Matrix.reindex (doubleEquiv (halfDim d N T₀)) (Equiv.refl _) <|
    Matrix.of fun r j ↦
      Sum.elim (fun p ↦ barC d N T₀ a p j) (fun p ↦ -(barC d N T₀ a p j)) r

@[simp]
lemma procC_apply_inl (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin (halfDim d N T₀)) (j : Fin d) :
    procC d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inl p)) j = barC d N T₀ a p j := by
  simp [procC]

@[simp]
lemma procC_apply_inr (d N T₀ : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin (halfDim d N T₀)) (j : Fin d) :
    procC d N T₀ a (doubleEquiv (halfDim d N T₀) (Sum.inr p)) j = -(barC d N T₀ a p j) := by
  simp [procC]

/-- The full bias vector `ζ` of Procedure 1 (`main.tex:465-469`). -/
def procZeta (d N T₀ : ℕ) (ζ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
  WithLp.toLp 2 (fun r ↦
    Sum.elim (fun p ↦ barZeta d N T₀ ζ p) (fun p ↦ -(barZeta d N T₀ ζ p))
      ((doubleEquiv (halfDim d N T₀)).symm r))

@[simp]
lemma procZeta_apply_inl (d N T₀ : ℕ) (ζ : Fin N → ℝ) (p : Fin (halfDim d N T₀)) :
    procZeta d N T₀ ζ (doubleEquiv (halfDim d N T₀) (Sum.inl p)) = barZeta d N T₀ ζ p := by
  simp [procZeta]

@[simp]
lemma procZeta_apply_inr (d N T₀ : ℕ) (ζ : Fin N → ℝ) (p : Fin (halfDim d N T₀)) :
    procZeta d N T₀ ζ (doubleEquiv (halfDim d N T₀) (Sum.inr p)) = -barZeta d N T₀ ζ p := by
  simp [procZeta]

/-- The `ESNParams` constructed by Procedure 1 from sampled weights `(a, ζ)`. -/
def procESNParams (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    ESNParams (esnDim d N T₀) d where
  A := procA d N T₀ a
  C := procC d N T₀ a
  zeta := procZeta d N T₀ ζ

@[simp]
lemma procESNParams_A (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    (procESNParams d N T₀ a ζ).A = procA d N T₀ a := by rfl

@[simp]
lemma procESNParams_C (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    (procESNParams d N T₀ a ζ).C = procC d N T₀ a := by rfl

@[simp]
lemma procESNParams_zeta (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    (procESNParams d N T₀ a ζ).zeta = procZeta d N T₀ ζ := by rfl

/-- Sample space of random draws `(A₁, ..., A_N; ζ₁, ..., ζ_N)` in Procedure 1. -/
abbrev ProcSampleSpace (d N T₀ : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) × (Fin N → ℝ)

/-- Joint probability measure of the random ESN weight draws `(A₁, ..., A_N; ζ₁, ..., ζ_N)`
in Procedure 1 (`main.tex:406`), built from canonical `TauCeti.Probability.uniformBallMeasure`
and `TauCeti.Probability.uniformMeasure`. -/
noncomputable def procWeightMeasure (d N T₀ : ℕ) (R M : ℝ) : Measure (ProcSampleSpace d N T₀) :=
  (Measure.pi fun _ : Fin N ↦
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R).prod
    (Measure.pi fun _ : Fin N ↦
      TauCeti.Probability.uniformMeasure (-(max (M * R) 1)) (max (M * R) 1))

/-- Definitional equation for `procWeightMeasure`. -/
theorem procWeightMeasure_def (d N T₀ : ℕ) (R M : ℝ) :
    procWeightMeasure d N T₀ R M =
      (Measure.pi fun _ : Fin N ↦
          TauCeti.Probability.uniformBallMeasure
            (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R).prod
        (Measure.pi fun _ : Fin N ↦
          TauCeti.Probability.uniformMeasure (-(max (M * R) 1)) (max (M * R) 1)) := by rfl

/-- For `R > 0`, `procWeightMeasure d N T₀ R M` is a probability measure. -/
theorem isProbabilityMeasure_procWeightMeasure (d N T₀ : ℕ) {R : ℝ} (hR : 0 < R) (M : ℝ) :
    IsProbabilityMeasure (procWeightMeasure d N T₀ R M) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hL : (0 : ℝ) < max (M * R) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-(max (M * R) 1)) (max (M * R) 1)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [procWeightMeasure_def]
  infer_instance

/-! ### Past σ-algebra, stationarity, and ergodicity for two-sided processes -/

/-- The past σ-algebra `ℱ₀ = σ(z_j : j ≤ 0)` on `(ℝ^d)^ℤ`. -/
@[instance_reducible]
def pastSigmaAlgebra (d : ℕ) : MeasurableSpace (SeqSpace d) :=
  ⨆ (j : ℤ) (_ : j ≤ 0), MeasurableSpace.comap (fun z : SeqSpace d ↦ z j) inferInstance

/-- Definitional equation for `pastSigmaAlgebra`. -/
theorem pastSigmaAlgebra_def (d : ℕ) :
    pastSigmaAlgebra d =
      ⨆ (j : ℤ) (_ : j ≤ 0),
        MeasurableSpace.comap (fun z : SeqSpace d ↦ z j) inferInstance := by rfl

/-- `pastSigmaAlgebra d` is a sub-σ-algebra of the product σ-algebra on `(ℝ^d)^ℤ`. -/
theorem pastSigmaAlgebra_le (d : ℕ) :
    pastSigmaAlgebra d ≤ (inferInstance : MeasurableSpace (SeqSpace d)) := by
  rw [pastSigmaAlgebra_def]
  refine iSup₂_le fun j _ ↦ ?_
  exact (measurable_pi_apply j).comap_le

/-- Coordinate evaluation `z ↦ z j` for `j ≤ 0` is `pastSigmaAlgebra d`-measurable. -/
theorem measurable_past_eval (d : ℕ) {j : ℤ} (hj : j ≤ 0) :
    Measurable[pastSigmaAlgebra d] (fun z : SeqSpace d ↦ z j) := by
  have hle : MeasurableSpace.comap (fun z : SeqSpace d ↦ z j) inferInstance ≤
      pastSigmaAlgebra d := le_iSup₂_of_le j hj le_rfl
  exact (Measurable.of_comap_le le_rfl).mono hle le_rfl

/-- `pastWindowVec d T₀` is `pastSigmaAlgebra d`-measurable. -/
theorem measurable_past_pastWindowVec (d T₀ : ℕ) :
    Measurable[pastSigmaAlgebra d] (pastWindowVec d T₀) := by
  have htoLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) :
      (Fin (d * (T₀ + 1)) → ℝ) → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [pastWindowVec_def]
  refine htoLp.comp ((@measurable_pi_iff _ _ _ (pastSigmaAlgebra d) _ _).mpr fun idx ↦ ?_)
  have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v ((windowEquiv d T₀).symm idx).2) :=
    (PiLp.continuous_apply 2 _ _).measurable
  have hj : (-(((windowEquiv d T₀).symm idx).1 : ℤ)) ≤ 0 := by omega
  exact hcoord.comp (measurable_past_eval d hj)

/-- Shift-pushforward characterization of stationarity (Definition 3.1, `main.tex:496-498`):
the law `μ` on `(ℝ^d)^ℤ` is stationary if `timeShift d` is `μ`-measure-preserving. -/
def IsStationaryProcess {d : ℕ} (μ : Measure (SeqSpace d)) : Prop :=
  MeasurePreserving (timeShift d) μ μ

/-- Definitional equation for `IsStationaryProcess`. -/
theorem isStationaryProcess_def {d : ℕ} (μ : Measure (SeqSpace d)) :
    IsStationaryProcess μ = MeasurePreserving (timeShift d) μ μ := by rfl

@[simp]
lemma isStationaryProcess_iff {d : ℕ} {μ : Measure (SeqSpace d)} :
    IsStationaryProcess μ ↔ MeasurePreserving (timeShift d) μ μ := by exact Iff.rfl

/-- Stationarity implies equality of all finite-dimensional marginals shifted by any `ℓ : ℕ`
(matching Definition 3.1, `main.tex:496-498`). -/
theorem IsStationaryProcess.map_restrict_shift {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (ℓ : ℕ) (I : Finset ℤ) :
    μ.map (fun z (i : I) ↦ z ((i : ℤ) + (ℓ : ℤ))) = μ.map (fun z (i : I) ↦ z (i : ℤ)) := by
  have hiter : MeasurePreserving ((⇑(timeShift d))^[ℓ]) μ μ := hstat.iterate ℓ
  have hmeas : Measurable (fun z : SeqSpace d ↦ fun i : I ↦ z (i : ℤ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℤ)
  have hcomp :
      (fun z : SeqSpace d ↦ fun i : I ↦ z ((i : ℤ) + (ℓ : ℤ))) =
        (fun z : SeqSpace d ↦ fun i : I ↦ z (i : ℤ)) ∘ (⇑(timeShift d))^[ℓ] := by
    ext z i j
    simp [timeShift_iterate_apply]
  rw [hcomp, ← Measure.map_map hmeas hiter.measurable, hiter.map_eq]

/-- A two-sided stationary process with law `μ` on `(ℝ^d)^ℤ` is stationary ergodic
(Definition 3.2, `main.tex:500-506`) if `timeShift d` is ergodic with respect to `μ`. -/
def IsErgodicProcess {d : ℕ} (μ : Measure (SeqSpace d)) : Prop :=
  Ergodic (timeShift d) μ

/-- Definitional equation for `IsErgodicProcess`. -/
theorem isErgodicProcess_def {d : ℕ} (μ : Measure (SeqSpace d)) :
    IsErgodicProcess μ = Ergodic (timeShift d) μ := by rfl

@[simp]
lemma isErgodicProcess_iff {d : ℕ} {μ : Measure (SeqSpace d)} :
    IsErgodicProcess μ ↔ Ergodic (timeShift d) μ := by exact Iff.rfl

/-- Every stationary ergodic process is stationary. -/
theorem IsErgodicProcess.isStationaryProcess {d : ℕ} {μ : Measure (SeqSpace d)}
    (herg : IsErgodicProcess μ) : IsStationaryProcess μ :=
  herg.toMeasurePreserving

/-- For a stationary ergodic two-sided process, the inverse shift `T⁻¹` is also ergodic. -/
theorem IsErgodicProcess.ergodic_symm {d : ℕ} {μ : Measure (SeqSpace d)}
    (herg : IsErgodicProcess μ) : Ergodic (timeShift d).symm μ := by
  let e : SeqSpace d ≃ᵐ SeqSpace d := (timeShift d).toMeasurableEquiv
  have he : Ergodic e μ := herg
  exact he.symm

end

end Papers.arxiv_2102_06258
