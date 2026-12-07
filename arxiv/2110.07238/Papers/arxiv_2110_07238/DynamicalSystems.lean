module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2110_07238.Architectures

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Discrete-Time Jacobians, BPTT Tangent Expansion, and Lyapunov Exponents

This module develops the discrete-time dynamical systems, backpropagation-through-time (BPTT)
gradient decompositions, and Lyapunov exponent definitions from Section 3.1 and
Appendices A.1.2--A.1.4 (Appendices A.1.2, A.1.3, and A.1.4) of
Mikhaeil, Monfared, and Durstewitz (`arXiv:2110.07238v3`):

- Ordered reverse-time products of linear operators (`clmProd`, `clmSubProd`) and real matrices
  (`matProd`, `matSubProd`) matching $\prod_{k=0}^{T-r-1} J_{T-k}$, together with the iterated
  Fréchet chain rule (`hasFDerivAt_iterate`, `hasFDerivAt_seqOrbit`) for autonomous and
  non-autonomous trajectories.
- Rigorous BPTT tangent-vector recursion (`bpttTangent`, `hasFDerivAt_paramOrbit`) and exact
  closed-form series expansion (`bpttTangent_eq_sum`, Eq. (23)), plus the loss
  gradient decomposition (`totalLoss`, `hasFDerivAt_totalLoss`, Eq. (5),
  Eq. (21), Eq. (22)).
- Architectural specializations of immediate parameter derivatives and tangent expansions:
  `StandardRNN.hasFDerivAt_withWeightEntry` (Eq. (30)),
  `PLRNN.hasFDerivAt_withConnWeightEntry` (Appendix A.1.3), bias entry derivatives, and
  block-matrix LSTM Jacobians (`fromBlocks_jacobian`, Eq. (41), Eq. (46)).
- Top Lyapunov exponent (`HasTopLyapunovExp`, `HasTopLyapunovExpCLM`), predictability time
  `predictabilityTime` (Eq. (18)), and the bridge to the Furstenberg--Kesten
  theorem (`MeasureTheory.operatorCocycle`,
  `Ergodic.ae_tendsto_logOperatorCocycle_div_subadditiveConstant`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_07238.clmProd`, `Papers.arxiv_2110_07238.clmSubProd`,
  `Papers.arxiv_2110_07238.matProd`, `Papers.arxiv_2110_07238.matSubProd`:
  ordered backward products of step Jacobians.
- `Papers.arxiv_2110_07238.seqOrbit`, `Papers.arxiv_2110_07238.hasFDerivAt_iterate`,
  `Papers.arxiv_2110_07238.hasFDerivAt_seqOrbit`: trajectory chain rules.
- `Papers.arxiv_2110_07238.paramOrbit`, `Papers.arxiv_2110_07238.bpttTangent`,
  `Papers.arxiv_2110_07238.bpttTangent_eq_sum`,
  `Papers.arxiv_2110_07238.hasFDerivAt_paramOrbit`: exact BPTT tangent expansion.
- `Papers.arxiv_2110_07238.totalLoss`, `Papers.arxiv_2110_07238.hasFDerivAt_totalLoss`:
  loss gradient decomposition.
- `Papers.arxiv_2110_07238.StandardRNN.hasFDerivAt_withWeightEntry`,
  `Papers.arxiv_2110_07238.PLRNN.hasFDerivAt_withConnWeightEntry`,
  `Papers.arxiv_2110_07238.lstmHiddenProj`,
  `Papers.arxiv_2110_07238.hasFDerivAt_lstmHiddenStepLoss`,
  `Papers.arxiv_2110_07238.fromBlocks_mul_twoStep`: architectural BPTT specializations.
- `Papers.arxiv_2110_07238.HasTopLyapunovExp`,
  `Papers.arxiv_2110_07238.HasTopLyapunovExpCLM`,
  `Papers.arxiv_2110_07238.predictabilityTime`,
  `Papers.arxiv_2110_07238.ergodic_ae_hasTopLyapunovExpCLM`: Lyapunov exponent definitions and
  ergodic Furstenberg--Kesten bridge.

## Source correspondence

- `neurips_2022.tex` Eq. (3), Eq. (4), Eq. (5),
  Eq. (6) (lines 264--329): `clmProd`, `matProd`, `HasTopLyapunovExp`,
  `hasFDerivAt_totalLoss`.
- `neurips_2022.tex` Appendix A.1.2 (Eqs. (21)--(30),
  lines 1043--1130): `bpttTangent_eq_sum`, `StandardRNN.hasFDerivAt_withWeightEntry`.
- `neurips_2022.tex` Appendix A.1.3 (lines 1161--1170):
  `PLRNN.hasFDerivAt_withConnWeightEntry`.
- `neurips_2022.tex` Appendix A.1.4 (Eq. (38), Eq. (41),
  Eq. (46), lines 1224--1306): `lstmHiddenProj`, `hasFDerivAt_lstmHiddenStepLoss`,
  `fromBlocks_mul_twoStep`, `lstm_blockMatrix_fderiv_iterate`.
- `neurips_2022.tex` Section 4.1 Eq. (18) (line 715): `predictabilityTime`.

## Formalization notes

None in this module; see `Papers/arxiv_2110_07238/README.md`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

/-! ### Ordered Jacobian Products and Trajectory Chain Rules -/

section OrderedProducts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered composition `J (n - 1) ∘ ... ∘ J 0` of `n` step linear maps `J : ℕ → E →L[ℝ] E`,
corresponding to `J_{n+1} ⋯ J_2` in 1-based time indexing. -/
@[expose]
def clmProd (J : ℕ → E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n + 1 => (J n).comp (clmProd J n)

lemma clmProd_def (J : ℕ → E →L[ℝ] E) (n : ℕ) :
    clmProd J n = Nat.rec (motive := fun _ ↦ E →L[ℝ] E)
      (ContinuousLinearMap.id ℝ E) (fun k ih ↦ (J k).comp ih) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [clmProd, ih]

@[simp, grind =]
lemma clmProd_zero (J : ℕ → E →L[ℝ] E) : clmProd J 0 = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
lemma clmProd_succ (J : ℕ → E →L[ℝ] E) (n : ℕ) :
    clmProd J (n + 1) = (J n).comp (clmProd J n) := by rfl

lemma clmProd_one (J : ℕ → E →L[ℝ] E) : clmProd J 1 = J 0 := by
  ext x; rfl

/-- Sub-interval ordered composition `J (t - 1) ∘ ... ∘ J r` for `r ≤ t`, corresponding to
`∂z_{t+1} / ∂z_{r+1}` (Eq. (6)). -/
@[expose]
def clmSubProd (J : ℕ → E →L[ℝ] E) (r t : ℕ) : E →L[ℝ] E :=
  clmProd (fun k ↦ J (r + k)) (t - r)

lemma clmSubProd_def (J : ℕ → E →L[ℝ] E) (r t : ℕ) :
    clmSubProd J r t = clmProd (fun k ↦ J (r + k)) (t - r) := by rfl

@[simp, grind =]
lemma clmSubProd_self (J : ℕ → E →L[ℝ] E) (r : ℕ) :
    clmSubProd J r r = ContinuousLinearMap.id ℝ E := by
  simp [clmSubProd]

@[simp, grind =]
lemma clmSubProd_zero (J : ℕ → E →L[ℝ] E) (t : ℕ) :
    clmSubProd J 0 t = clmProd J t := by
  simp [clmSubProd]

lemma clmSubProd_succ_right (J : ℕ → E →L[ℝ] E) {r t : ℕ} (hrt : r ≤ t) :
    clmSubProd J r (t + 1) = (J t).comp (clmSubProd J r t) := by
  have hsub : t + 1 - r = (t - r) + 1 := by omega
  have hadd : r + (t - r) = t := by omega
  rw [clmSubProd_def, hsub, clmProd_succ, hadd, clmSubProd_def]

/-- Multiplicative cocycle law `clmSubProd J r t = (clmSubProd J s t).comp (clmSubProd J r s)`
for `r ≤ s ≤ t`. -/
theorem clmSubProd_comp (J : ℕ → E →L[ℝ] E) {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    clmSubProd J r t = (clmSubProd J s t).comp (clmSubProd J r s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ m ih =>
    have hrm : r ≤ s + m := hrs.trans (Nat.le_add_right s m)
    rw [← add_assoc, clmSubProd_succ_right J hrm,
      clmSubProd_succ_right J (Nat.le_add_right s m), ih (Nat.le_add_right s m),
      ContinuousLinearMap.comp_assoc]

lemma clmSubProd_succ_left (J : ℕ → E →L[ℝ] E) {r t : ℕ} (hrt : r < t) :
    clmSubProd J r t = (clmSubProd J (r + 1) t).comp (J r) := by
  have h1 := clmSubProd_comp J (Nat.le_succ r) hrt
  have hr1 : clmSubProd J r (r + 1) = J r := by
    rw [clmSubProd_succ_right J le_rfl, clmSubProd_self, ContinuousLinearMap.comp_id]
  rwa [hr1] at h1

/-- Submultiplicative operator-norm bound `‖clmProd J n‖ ≤ ∏ k ∈ Finset.range n, ‖J k‖`. -/
theorem norm_clmProd_le (J : ℕ → E →L[ℝ] E) (n : ℕ) :
    ‖clmProd J n‖ ≤ ∏ k ∈ Finset.range n, ‖J k‖ := by
  induction n with
  | zero =>
    simp only [clmProd_zero, Finset.range_zero, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [clmProd_succ, Finset.prod_range_succ, mul_comm]
    exact ((J k).opNorm_comp_le (clmProd J k)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Ordered matrix product `J (n - 1) * ... * J 0` of real `ι × ι` step Jacobians. -/
@[expose]
def matProd {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | n + 1 => J n * matProd J n

lemma matProd_def {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    matProd J n = Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ)
      1 (fun k ih ↦ J k * ih) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [matProd, ih]

@[simp, grind =]
lemma matProd_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) :
    matProd J 0 = 1 := by rfl

@[simp, grind =]
lemma matProd_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    matProd J (n + 1) = J n * matProd J n := by rfl

lemma matProd_one {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) :
    matProd J 1 = J 0 := by
  simp [matProd]

lemma matProd_const {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ) :
    matProd (fun _ ↦ A) n = A ^ n := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih, pow_succ']

/-- Sub-interval ordered matrix product `J (t - 1) * ... * J r` for `r ≤ t`. -/
@[expose]
def matSubProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (r t : ℕ) : Matrix ι ι ℝ :=
  matProd (fun k ↦ J (r + k)) (t - r)

lemma matSubProd_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (r t : ℕ) :
    matSubProd J r t = matProd (fun k ↦ J (r + k)) (t - r) := by rfl

@[simp, grind =]
lemma matSubProd_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (r : ℕ) :
    matSubProd J r r = 1 := by
  simp [matSubProd]

@[simp, grind =]
lemma matSubProd_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    matSubProd J 0 t = matProd J t := by
  simp [matSubProd]

lemma matSubProd_succ_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {r t : ℕ} (hrt : r ≤ t) :
    matSubProd J r (t + 1) = J t * matSubProd J r t := by
  have hsub : t + 1 - r = (t - r) + 1 := by omega
  have hadd : r + (t - r) = t := by omega
  rw [matSubProd_def, hsub, matProd_succ, hadd, matSubProd_def]

/-- Matrix cocycle identity `matSubProd J r t = matSubProd J s t * matSubProd J r s`. -/
theorem matSubProd_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    matSubProd J r t = matSubProd J s t * matSubProd J r s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ m ih =>
    have hrm : r ≤ s + m := hrs.trans (Nat.le_add_right s m)
    rw [← add_assoc, matSubProd_succ_right J hrm,
      matSubProd_succ_right J (Nat.le_add_right s m), ih (Nat.le_add_right s m), Matrix.mul_assoc]

lemma matSubProd_succ_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {r t : ℕ} (hrt : r < t) :
    matSubProd J r t = matSubProd J (r + 1) t * J r := by
  have h1 := matSubProd_mul J (Nat.le_succ r) hrt
  have hr1 : matSubProd J r (r + 1) = J r := by
    rw [matSubProd_succ_right J le_rfl, matSubProd_self, Matrix.mul_one]
  rwa [hr1] at h1

/-- Bridge between `Matrix.toEuclideanCLM` of `matProd` and `clmProd`. -/
@[simp, grind =]
theorem toEuclideanCLM_matProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matProd J n) =
      clmProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)) n := by
  induction n with
  | zero => simp [map_one]; rfl
  | succ k ih =>
    rw [matProd_succ, clmProd_succ, map_mul, ih]
    rfl

@[simp, grind =]
theorem toEuclideanCLM_matSubProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (r t : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matSubProd J r t) =
      clmSubProd (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)) r t :=
  toEuclideanCLM_matProd (fun k ↦ J (r + k)) (t - r)

/-- Submultiplicative `ℓ²` operator-norm bound `‖matProd J n‖ ≤ ∏ k ∈ Finset.range n, ‖J k‖`. -/
theorem norm_matProd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    ‖matProd J n‖ ≤ ∏ k ∈ Finset.range n, ‖J k‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_matProd]
  refine (norm_clmProd_le _ n).trans_eq ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact Matrix.l2_opNorm_toEuclideanCLM (J k)

/-- Submultiplicative `ℓ²` operator-norm bound for `matSubProd`. -/
theorem norm_matSubProd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (r t : ℕ) :
    ‖matSubProd J r t‖ ≤ ∏ k ∈ Finset.range (t - r), ‖J (r + k)‖ :=
  norm_matProd_le (fun k ↦ J (r + k)) (t - r)

end OrderedProducts

/-! ### Orbit Recursion and Iterated Jacobian Chain Rules -/

section OrbitChainRule

/-- Non-autonomous forward trajectory `seqOrbit F z₀ k` with `seqOrbit F z₀ 0 = z₀` and
`seqOrbit F z₀ (k + 1) = F k (seqOrbit F z₀ k)`. -/
@[expose]
def seqOrbit {X : Type*} (F : ℕ → X → X) (z₀ : X) : ℕ → X
  | 0 => z₀
  | k + 1 => F k (seqOrbit F z₀ k)

lemma seqOrbit_def {X : Type*} (F : ℕ → X → X) (z₀ : X) (n : ℕ) :
    seqOrbit F z₀ n = Nat.rec (motive := fun _ ↦ X) z₀ (fun k ih ↦ F k ih) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [seqOrbit, ih]

@[simp, grind =]
lemma seqOrbit_zero {X : Type*} (F : ℕ → X → X) (z₀ : X) : seqOrbit F z₀ 0 = z₀ := by rfl

@[simp, grind =]
lemma seqOrbit_succ {X : Type*} (F : ℕ → X → X) (z₀ : X) (k : ℕ) :
    seqOrbit F z₀ (k + 1) = F k (seqOrbit F z₀ k) := by rfl

lemma seqOrbit_const {X : Type*} (f : X → X) (z₀ : X) (n : ℕ) :
    seqOrbit (fun _ ↦ f) z₀ n = f^[n] z₀ := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

lemma seqOrbit_eq_nonAutOrbit {X : Type*} (F : ℕ → X → X) (z₀ : X) (n : ℕ) :
    seqOrbit F z₀ n = nonAutOrbit (fun z t ↦ F t z) z₀ 0 n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Iterated Jacobian chain rule along a non-autonomous trajectory `seqOrbit F · n`
(Eq. (6)). -/
theorem hasFDerivAt_seqOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (J : ℕ → E →L[ℝ] E) (z₀ : E) (n : ℕ)
    (hF : ∀ k < n, HasFDerivAt (F k) (J k) (seqOrbit F z₀ k)) :
    HasFDerivAt (fun z ↦ seqOrbit F z n) (clmProd J n) z₀ := by
  induction n with
  | zero => exact hasFDerivAt_id z₀
  | succ k ih =>
    have ih' := ih fun m hm ↦ hF m (Nat.lt_succ_of_lt hm)
    exact (hF k (Nat.lt_succ_self k)).comp z₀ ih'

/-- Autonomous iterated Jacobian chain rule `HasFDerivAt (f^[n]) (clmProd J n) z₀`. -/
theorem hasFDerivAt_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (J : ℕ → E →L[ℝ] E) (z₀ : E) (n : ℕ)
    (hf : ∀ k < n, HasFDerivAt f (J k) (f^[k] z₀)) :
    HasFDerivAt (f^[n]) (clmProd J n) z₀ := by
  have hseq := hasFDerivAt_seqOrbit (fun _ ↦ f) J z₀ n fun k hk ↦ by
    simpa [seqOrbit_const] using hf k hk
  simpa only [seqOrbit_const] using hseq

/-- Exact `fderiv` identity for autonomous trajectories when `f` is differentiable along the
first `n` steps of the orbit. -/
theorem fderiv_iterate_eq_clmProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (z₀ : E) (n : ℕ)
    (hf : ∀ k < n, DifferentiableAt ℝ f (f^[k] z₀)) :
    fderiv ℝ (f^[n]) z₀ = clmProd (fun k ↦ fderiv ℝ f (f^[k] z₀)) n :=
  (hasFDerivAt_iterate f (fun k ↦ fderiv ℝ f (f^[k] z₀)) z₀ n fun k hk ↦
    (hf k hk).hasFDerivAt).fderiv

end OrbitChainRule

/-! ### BPTT Tangent Vector Expansion and Loss Gradients (Appendix A.1.2) -/

section BPTTOrbitDefs

/-- Forward trajectory `paramOrbit F z₀ θ k` for a parameterized discrete-time system `F k θ z`
initialized at `z₀` (independent of `θ`). -/
@[expose]
def paramOrbit {Θ E : Type*} (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ) : ℕ → E
  | 0 => z₀
  | k + 1 => F k θ (paramOrbit F z₀ θ k)

@[simp, grind =]
lemma paramOrbit_zero {Θ E : Type*} (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ) :
    paramOrbit F z₀ θ 0 = z₀ := by rfl

@[simp, grind =]
lemma paramOrbit_succ {Θ E : Type*} (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ) (k : ℕ) :
    paramOrbit F z₀ θ (k + 1) = F k θ (paramOrbit F z₀ θ k) := by rfl

/-- Total loss `L(θ) = ∑ t < T, L_t(z_t(θ))` along a parameterized trajectory (Eq. (21)). -/
@[expose]
def totalLoss {Θ E : Type*} (L : ℕ → E → ℝ) (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ) (T : ℕ) :
    ℝ :=
  ∑ t ∈ Finset.range T, L t (paramOrbit F z₀ θ t)

lemma totalLoss_def {Θ E : Type*} (L : ℕ → E → ℝ) (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ)
    (T : ℕ) :
    totalLoss L F z₀ θ T = ∑ t ∈ Finset.range T, L t (paramOrbit F z₀ θ t) := by rfl

end BPTTOrbitDefs

section BPTTEquations

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive BPTT tangent operator `∂z_{n+1} / ∂θ` defined by `T_0 = 0` and
`T_{n+1} = Dθ n + (Dz n) ∘ T_n`, where `Dθ k = ∂^+ z_{k+2} / ∂θ` and `Dz k = J_{k+2}`. -/
@[expose]
def bpttTangent (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) : ℕ → Θ →L[ℝ] E
  | 0 => 0
  | n + 1 => Dθ n + (Dz n).comp (bpttTangent Dθ Dz n)

@[simp, grind =]
lemma bpttTangent_zero (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) :
    bpttTangent Dθ Dz 0 = 0 := by rfl

@[simp, grind =]
lemma bpttTangent_succ (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ) :
    bpttTangent Dθ Dz (n + 1) = Dθ n + (Dz n).comp (bpttTangent Dθ Dz n) := by rfl

private lemma clm_comp_finset_sum {ι : Type*} (s : Finset ι) (L : E →L[ℝ] E)
    (g : ι → Θ →L[ℝ] E) :
    L.comp (∑ i ∈ s, g i) = ∑ i ∈ s, L.comp (g i) := by
  ext v
  simp [map_sum]

/-- Exact closed-form BPTT tangent vector series Eq. (23) (line 1068):
for `n ≥ 1` (`T = n + 1 ≥ 2`),
`bpttTangent Dθ Dz (n + 1) = Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)) ∘ Dθ t`.
-/
theorem bpttTangent_eq_sum (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ) :
    bpttTangent Dθ Dz (n + 1) =
      Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [bpttTangent_succ, ih, ContinuousLinearMap.comp_add, clm_comp_finset_sum,
      Finset.sum_range_succ, clmSubProd_succ_right Dz le_rfl, clmSubProd_self,
      ContinuousLinearMap.comp_id, add_assoc]
    congr 1
    rw [add_comm ((Dz (m + 1)).comp (Dθ m))]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t + 1 ≤ m + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
    rw [← ContinuousLinearMap.comp_assoc, ← clmSubProd_succ_right Dz htm, Nat.add_assoc]

/-- Full BPTT derivative theorem: if each step map `(θ', z') ↦ F k θ' z'` has joint Fréchet
derivative `(Dθ k).coprod (Dz k)` at `(θ, paramOrbit F z₀ θ k)`, then `paramOrbit F z₀ · n` has
Fréchet derivative `bpttTangent Dθ Dz n` at `θ`. -/
theorem hasFDerivAt_paramOrbit (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ)
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ)
    (hF : ∀ k < n, HasFDerivAt (fun p : Θ × E ↦ F k p.1 p.2)
      ((Dθ k).coprod (Dz k)) (θ, paramOrbit F z₀ θ k)) :
    HasFDerivAt (fun θ' ↦ paramOrbit F z₀ θ' n) (bpttTangent Dθ Dz n) θ := by
  induction n with
  | zero =>
    simpa [paramOrbit, bpttTangent] using hasFDerivAt_const z₀ θ
  | succ k ih =>
    have ih' := ih fun m hm ↦ hF m (Nat.lt_succ_of_lt hm)
    have hpair : HasFDerivAt (fun θ' : Θ ↦ (θ', paramOrbit F z₀ θ' k))
        ((ContinuousLinearMap.id ℝ Θ).prod (bpttTangent Dθ Dz k)) θ :=
      (hasFDerivAt_id θ).prodMk ih'
    have hcomp := (hF k (Nat.lt_succ_self k)).comp θ hpair
    have hd : ((Dθ k).coprod (Dz k)).comp
        ((ContinuousLinearMap.id ℝ Θ).prod (bpttTangent Dθ Dz k)) =
        bpttTangent Dθ Dz (k + 1) := by
      ext v
      simp [bpttTangent_succ]
    rwa [hd] at hcomp

/-- Scalar-parameter BPTT tangent vector `∂z_{n+1}/∂θ ∈ E` matching Eq. (23)
for `θ : ℝ`. -/
@[expose]
def bpttVecTangent (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) : ℕ → E
  | 0 => 0
  | n + 1 => dθ n + Dz n (bpttVecTangent dθ Dz n)

@[simp, grind =]
lemma bpttVecTangent_zero (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) : bpttVecTangent dθ Dz 0 = 0 := by rfl

@[simp, grind =]
lemma bpttVecTangent_succ (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ) :
    bpttVecTangent dθ Dz (n + 1) = dθ n + Dz n (bpttVecTangent dθ Dz n) := by rfl

private lemma bpttTangent_span_apply_one (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ) :
    (bpttTangent (fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ k)) Dz n) 1 =
      bpttVecTangent dθ Dz n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [bpttTangent_succ, bpttVecTangent_succ, ih]

/-- Closed-form vector BPTT expansion for scalar parameters Eq. (23):
`bpttVecTangent dθ Dz (n + 1) = dθ n + ∑ t ∈ Finset.range n, clmSubProd Dz (t + 1) (n + 1) (dθ t)`.
-/
theorem bpttVecTangent_eq_sum (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ) :
    bpttVecTangent dθ Dz (n + 1) =
      dθ n + ∑ t ∈ Finset.range n, clmSubProd Dz (t + 1) (n + 1) (dθ t) := by
  have hclm := bpttTangent_eq_sum (fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ k)) Dz n
  rw [← bpttTangent_span_apply_one dθ Dz (n + 1), hclm]
  simp [sum_apply]

/-- Scalar-parameter derivative theorem for `paramOrbit`: computes `HasDerivAt` directly from
joint Fréchet differentiability in `(θ, z)`. -/
theorem hasDerivAt_paramOrbit (F : ℕ → ℝ → E → E) (z₀ : E) (θ : ℝ)
    (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E) (n : ℕ)
    (hF : ∀ k < n, HasFDerivAt (fun p : ℝ × E ↦ F k p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (dθ k)).coprod (Dz k))
      (θ, paramOrbit F z₀ θ k)) :
    HasDerivAt (fun θ' ↦ paramOrbit F z₀ θ' n) (bpttVecTangent dθ Dz n) θ := by
  have hf := hasFDerivAt_paramOrbit F z₀ θ
    (fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ k)) Dz n hF
  simpa [bpttTangent_span_apply_one] using hf.hasDerivAt

/-- Exact BPTT loss gradient decomposition Eq. (5), Eq. (21), and
Eq. (22): `∂L/∂θ = ∑ t < T, (∂L_t/∂z_t) ∘ (∂z_t/∂θ)`. -/
theorem hasFDerivAt_totalLoss (L : ℕ → E → ℝ) (F : ℕ → Θ → E → E) (z₀ : E) (θ : Θ) (T : ℕ)
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ)
    (hF : ∀ k < T, HasFDerivAt (fun p : Θ × E ↦ F k p.1 p.2)
      ((Dθ k).coprod (Dz k)) (θ, paramOrbit F z₀ θ k))
    (hL : ∀ t < T, HasFDerivAt (L t) (DL t) (paramOrbit F z₀ θ t)) :
    HasFDerivAt (fun θ' ↦ totalLoss L F z₀ θ' T)
      (∑ t ∈ Finset.range T, (DL t).comp (bpttTangent Dθ Dz t)) θ := by
  change HasFDerivAt (fun θ' ↦ ∑ t ∈ Finset.range T, L t (paramOrbit F z₀ θ' t)) _ θ
  refine HasFDerivAt.fun_sum fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  exact (hL t htT).comp θ (hasFDerivAt_paramOrbit F z₀ θ Dθ Dz t fun k hk ↦ hF k (hk.trans htT))

end BPTTEquations

/-! ### Architectural BPTT Specializations (StandardRNN, PLRNN, LSTM) -/

section ArchitecturalDerivatives

/-- Perturb the `(m, k)` entry of `rnn.weight` to `δ`, holding all other parameters fixed. -/
@[expose]
def StandardRNN.withWeightEntry {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M) (δ : ℝ) :
    StandardRNN N M where
  weight := Matrix.of fun i j ↦ if i = m ∧ j = k then δ else rnn.weight i j
  inputWeight := rnn.inputWeight
  bias := rnn.bias
  act := rnn.act

lemma StandardRNN.withWeightEntry_def {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M)
    (δ : ℝ) :
    rnn.withWeightEntry m k δ =
      { weight := Matrix.of fun i j ↦ if i = m ∧ j = k then δ else rnn.weight i j
        inputWeight := rnn.inputWeight
        bias := rnn.bias
        act := rnn.act } := by
  rfl

@[simp, grind =]
lemma StandardRNN.withWeightEntry_weight {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M)
    (δ : ℝ) (i j : Fin M) :
    (rnn.withWeightEntry m k δ).weight i j = if i = m ∧ j = k then δ else rnn.weight i j :=
  rfl

@[simp, grind =]
lemma StandardRNN.withWeightEntry_inputWeight {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M)
    (δ : ℝ) :
    (rnn.withWeightEntry m k δ).inputWeight = rnn.inputWeight :=
  rfl

@[simp, grind =]
lemma StandardRNN.withWeightEntry_bias {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M) (δ : ℝ) :
    (rnn.withWeightEntry m k δ).bias = rnn.bias :=
  rfl

@[simp, grind =]
lemma StandardRNN.withWeightEntry_act {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M) (δ : ℝ) :
    (rnn.withWeightEntry m k δ).act = rnn.act :=
  rfl

@[simp, grind =]
lemma StandardRNN.withWeightEntry_self {N M : ℕ} (rnn : StandardRNN N M) (m k : Fin M) :
    rnn.withWeightEntry m k (rnn.weight m k) = rnn := by
  refine StandardRNN.ext ?_ rfl rfl rfl
  ext i j
  by_cases h : i = m ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- Perturb the `m`-th entry of `rnn.bias` to `δ`. -/
@[expose]
def StandardRNN.withBiasEntry {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) (δ : ℝ) :
    StandardRNN N M where
  weight := rnn.weight
  inputWeight := rnn.inputWeight
  bias := fun i ↦ if i = m then δ else rnn.bias i
  act := rnn.act

lemma StandardRNN.withBiasEntry_def {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) (δ : ℝ) :
    rnn.withBiasEntry m δ =
      { weight := rnn.weight
        inputWeight := rnn.inputWeight
        bias := fun i ↦ if i = m then δ else rnn.bias i
        act := rnn.act } :=
  rfl

@[simp, grind =]
lemma StandardRNN.withBiasEntry_weight {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) (δ : ℝ) :
    (rnn.withBiasEntry m δ).weight = rnn.weight :=
  rfl

@[simp, grind =]
lemma StandardRNN.withBiasEntry_inputWeight {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M)
    (δ : ℝ) :
    (rnn.withBiasEntry m δ).inputWeight = rnn.inputWeight :=
  rfl

@[simp, grind =]
lemma StandardRNN.withBiasEntry_bias {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) (δ : ℝ)
    (i : Fin M) :
    (rnn.withBiasEntry m δ).bias i = if i = m then δ else rnn.bias i :=
  rfl

@[simp, grind =]
lemma StandardRNN.withBiasEntry_act {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) (δ : ℝ) :
    (rnn.withBiasEntry m δ).act = rnn.act :=
  rfl

@[simp, grind =]
lemma StandardRNN.withBiasEntry_self {N M : ℕ} (rnn : StandardRNN N M) (m : Fin M) :
    rnn.withBiasEntry m (rnn.bias m) = rnn := by
  rcases rnn with ⟨w, iw, b, a⟩
  refine StandardRNN.ext rfl rfl ?_ rfl
  ext i
  by_cases him : i = m
  · subst him; simp
  · simp [him]

private lemma StandardRNN.preact_withWeightEntry_eq {N M : ℕ} (rnn : StandardRNN N M)
    (m k : Fin M) (δ : ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    (rnn.withWeightEntry m k δ).preact s z =
      rnn.preact s z + ((δ - rnn.weight m k) * z k) • EuclideanSpace.single m (1 : ℝ) := by
  ext i
  simp only [StandardRNN.preact_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, withWeightEntry_inputWeight, withWeightEntry_bias]
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte, mul_one, Matrix.mulVec, dotProduct, withWeightEntry_weight, true_and]
    have hsum :
        (∑ j : Fin M, (if j = k then δ else rnn.weight i j) * z.ofLp j) =
          (∑ j : Fin M, rnn.weight i j * z.ofLp j) + (δ - rnn.weight i k) * z k := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ (if j = k then δ else rnn.weight i j) * z.ofLp j) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ rnn.weight i j * z.ofLp j) (Finset.mem_univ k)]
      have hrest :
          ∑ j ∈ Finset.univ.erase k, (if j = k then δ else rnn.weight i j) * z.ofLp j =
            ∑ j ∈ Finset.univ.erase k, rnn.weight i j * z.ofLp j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [↓reduceIte]
      change δ * z k + _ = rnn.weight i k * z k + _ + (δ - rnn.weight i k) * z k
      ring
    rw [hsum]
    ring
  · simp only [him, Matrix.mulVec, dotProduct, withWeightEntry_weight, false_and, ↓reduceIte,
      mul_zero, add_zero]

private lemma StandardRNN.preact_withBiasEntry_eq {N M : ℕ} (rnn : StandardRNN N M)
    (m : Fin M) (δ : ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    (rnn.withBiasEntry m δ).preact s z =
      rnn.preact s z + (δ - rnn.bias m) • EuclideanSpace.single m (1 : ℝ) := by
  ext i
  simp only [StandardRNN.preact_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, withBiasEntry_weight, withBiasEntry_inputWeight,
    withBiasEntry_bias]
  by_cases him : i = m
  · subst him; simp
  · simp [him]

/-- Exact joint Fréchet derivative of `(δ, z) ↦ (rnn.withWeightEntry m k δ).step s z` at
`(rnn.weight m k, z)` for `StandardRNN`, proving the immediate weight entry derivative
`∂^+ z / ∂w_{mk} = z_k f'(preact_m) e_m` (Eq. (30), line 1112). -/
theorem StandardRNN.hasFDerivAt_withWeightEntry {N M : ℕ} (rnn : StandardRNN N M)
    (m k : Fin M) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) {f' : ℝ → ℝ}
    (hf : ∀ i : Fin M, HasDerivAt rnn.act (f' (rnn.preact s z i)) (rnn.preact s z i)) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withWeightEntry m k p.1).step s p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          ((z k * f' (rnn.preact s z m)) • EuclideanSpace.single m (1 : ℝ))).coprod
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)))
      (rnn.weight m k, z) := by
  let L_pre : ℝ × EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (z k • EuclideanSpace.single m (1 : ℝ))).coprod
      (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight)
  have hsnd : HasFDerivAt (Prod.snd : ℝ × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) (rnn.weight m k, z) :=
    hasFDerivAt_snd
  have hmul : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (p.1 - rnn.weight m k) * p.2 k)
      (z k • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M)))
      (rnn.weight m k, z) := by
    have ha : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.1 - rnn.weight m k)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))) (rnn.weight m k, z) :=
      hasFDerivAt_fst.sub_const (rnn.weight m k)
    have hb : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.2 k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M)))) (rnn.weight m k, z) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (rnn.weight m k, z) hsnd
    simpa [sub_self, zero_smul, add_zero, mul_comm] using ha.fun_mul hb
  have hsmul : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        ((p.1 - rnn.weight m k) * p.2 k) • EuclideanSpace.single m (1 : ℝ))
      ((z k • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
        (EuclideanSpace.single m (1 : ℝ))) (rnn.weight m k, z) :=
    hmul.smul_const (EuclideanSpace.single m (1 : ℝ))
  have hpre : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withWeightEntry m k p.1).preact s p.2)
      L_pre (rnn.weight m k, z) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withWeightEntry m k p.1).preact s p.2) =
        fun p ↦ rnn.preact s p.2 +
          ((p.1 - rnn.weight m k) * p.2 k) • EuclideanSpace.single m (1 : ℝ) := by
      ext p i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i)
        (rnn.preact_withWeightEntry_eq m k p.1 s p.2)
    rw [heq]
    have hadd := ((rnn.hasFDerivAt_preact s z).comp (rnn.weight m k, z) hsnd).add hsmul
    have hL :
        (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) +
          (z k • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
            (EuclideanSpace.single m (1 : ℝ)) =
          L_pre := by
      refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
      dsimp only [L_pre]
      simp [smul_eq_mul, add_comm, mul_comm]
    rwa [hL] at hadd
  have hvec : HasFDerivAt (vecAct rnn.act)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)))
      ((rnn.withWeightEntry m k (rnn.weight m k)).preact s z) := by
    simpa [withWeightEntry_self] using (hasFDerivAt_vecAct hf)
  have hact := hvec.comp (rnn.weight m k, z) hpre
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withWeightEntry m k p.1).step s p.2) =
      vecAct rnn.act ∘ fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withWeightEntry m k p.1).preact s p.2 := by
    rfl
  have hd :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)) ∘SL L_pre =
        (ContinuousLinearMap.toSpanSingleton ℝ
            ((z k * f' (rnn.preact s z m)) • EuclideanSpace.single m (1 : ℝ))).coprod
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)) := by
    refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
    dsimp only [L_pre]
    rw [StandardRNN.jacobianMatrix_def]
    simp [Matrix.mulVec_diagonal, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases him : i = m
    · subst him; simp
    · simp [him]
  rw [hfun, ← hd]
  exact hact

/-- Joint Fréchet derivative of `(δ, z) ↦ (rnn.withBiasEntry m δ).step s z` at `(rnn.bias m, z)`.
-/
theorem StandardRNN.hasFDerivAt_withBiasEntry {N M : ℕ} (rnn : StandardRNN N M)
    (m : Fin M) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) {f' : ℝ → ℝ}
    (hf : ∀ i : Fin M, HasDerivAt rnn.act (f' (rnn.preact s z i)) (rnn.preact s z i)) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withBiasEntry m p.1).step s p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          (f' (rnn.preact s z m) • EuclideanSpace.single m (1 : ℝ))).coprod
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)))
      (rnn.bias m, z) := by
  let L_pre : ℝ × EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single m (1 : ℝ))).coprod
      (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight)
  have hsnd : HasFDerivAt (Prod.snd : ℝ × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) (rnn.bias m, z) :=
    hasFDerivAt_snd
  have hsmul : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (p.1 - rnn.bias m) • EuclideanSpace.single m (1 : ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
        (EuclideanSpace.single m (1 : ℝ))) (rnn.bias m, z) :=
    (hasFDerivAt_fst.sub_const (rnn.bias m)).smul_const (EuclideanSpace.single m (1 : ℝ))
  have hpre : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withBiasEntry m p.1).preact s p.2)
      L_pre (rnn.bias m, z) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBiasEntry m p.1).preact s p.2) =
        fun p ↦ rnn.preact s p.2 + (p.1 - rnn.bias m) • EuclideanSpace.single m (1 : ℝ) := by
      ext p i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i)
        (rnn.preact_withBiasEntry_eq m p.1 s p.2)
    rw [heq]
    have hadd := ((rnn.hasFDerivAt_preact s z).comp (rnn.bias m, z) hsnd).add hsmul
    have hL :
        (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) +
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
            (EuclideanSpace.single m (1 : ℝ)) =
          L_pre := by
      refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
      dsimp only [L_pre]
      simp [add_comm]
    rwa [hL] at hadd
  have hvec : HasFDerivAt (vecAct rnn.act)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)))
      ((rnn.withBiasEntry m (rnn.bias m)).preact s z) := by
    simpa [withBiasEntry_self] using (hasFDerivAt_vecAct hf)
  have hact := hvec.comp (rnn.bias m, z) hpre
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withBiasEntry m p.1).step s p.2) =
      vecAct rnn.act ∘ fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBiasEntry m p.1).preact s p.2 := by
    rfl
  have hd :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)) ∘SL L_pre =
        (ContinuousLinearMap.toSpanSingleton ℝ
            (f' (rnn.preact s z m) • EuclideanSpace.single m (1 : ℝ))).coprod
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)) := by
    refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
    dsimp only [L_pre]
    rw [StandardRNN.jacobianMatrix_def]
    simp [Matrix.mulVec_diagonal, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases him : i = m
    · subst him; simp
    · simp [him]
  rw [hfun, ← hd]
  exact hact

/-- Replace the full bias vector of `rnn : StandardRNN N M` by `b`. -/
@[expose]
def StandardRNN.withBias {N M : ℕ} (rnn : StandardRNN N M)
    (b : EuclideanSpace ℝ (Fin M)) : StandardRNN N M where
  weight := rnn.weight
  inputWeight := rnn.inputWeight
  bias := b.ofLp
  act := rnn.act

lemma StandardRNN.withBias_self {N M : ℕ} (rnn : StandardRNN N M) :
    rnn.withBias ((EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias) = rnn := by
  rcases rnn with ⟨w, iw, b, a⟩
  rfl

/-- Joint Fréchet derivative of `(b, z) ↦ (rnn.withBias b).step s z` at
`((EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias, z)`. -/
theorem StandardRNN.hasFDerivAt_withBias {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) {f' : ℝ → ℝ}
    (hf : ∀ i : Fin M, HasDerivAt rnn.act (f' (rnn.preact s z i)) (rnn.preact s z i)) :
    let b₀ : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias
    let Dθ : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i))
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBias p.1).step s p.2)
      (Dθ.coprod (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)))
      (b₀, z) := by
  intro b₀ Dθ
  let L_pre : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))).coprod
      (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight)
  have hpre : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBias p.1).preact s p.2)
      L_pre (b₀, z) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBias p.1).preact s p.2) =
        fun p ↦ rnn.preact s p.2 + (p.1 - b₀) := by
      ext p i
      simp [StandardRNN.preact_apply, StandardRNN.withBias, b₀]
    rw [heq]
    have hfst : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦ p.1 - b₀)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M)))
        (b₀, z) :=
      hasFDerivAt_fst.sub_const b₀
    have hsnd := (rnn.hasFDerivAt_preact s z).comp (b₀, z)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin M)) (F := EuclideanSpace ℝ (Fin M)))
    have hL :
        (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))) +
          ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M)) =
          L_pre := by
      refine ContinuousLinearMap.ext fun ⟨db, dz⟩ ↦ PiLp.ext fun i ↦ ?_
      simp [L_pre, add_comm]
    have hadd := hsnd.add hfst
    rw [hL] at hadd
    exact hadd
  have hvec : HasFDerivAt (vecAct rnn.act) Dθ ((rnn.withBias b₀).preact s z) := by
    rw [show (rnn.withBias b₀).preact s z = rnn.preact s z from by ext i; rfl]
    exact hasFDerivAt_vecAct hf
  have hact := hvec.comp (b₀, z) hpre
  have hfun : (fun p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withBias p.1).step s p.2) =
      vecAct rnn.act ∘ fun p ↦ (rnn.withBias p.1).preact s p.2 := rfl
  have hd : Dθ ∘SL L_pre =
      Dθ.coprod (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)) := by
    refine ContinuousLinearMap.ext fun ⟨db, dz⟩ ↦ PiLp.ext fun i ↦ ?_
    dsimp only [L_pre, Dθ]
    rw [StandardRNN.jacobianMatrix_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.id_apply, map_add, toEuclideanCLM_eq_symm_mulVec,
      toEuclideanCLM_eq_symm_mulVec, toEuclideanCLM_eq_symm_mulVec, toEuclideanCLM_eq_symm_mulVec]
    simp only [PiLp.add_apply]
    congr 1
    change ((Matrix.diagonal fun j ↦ f' (rnn.preact s z j)) *ᵥ (rnn.weight *ᵥ dz.ofLp)) i =
      (((Matrix.diagonal fun j ↦ f' (rnn.preact s z j)) * rnn.weight) *ᵥ dz.ofLp) i
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum,
      mul_assoc]
  rw [hfun, ← hd]
  exact hact

/-- Perturb the `(m, k)` entry of `p.connWeight` to `δ` in a `PLRNN`. -/
@[expose]
def PLRNN.withConnWeightEntry {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) : PLRNN N M where
  autoDiag := p.autoDiag
  connWeight := Matrix.of fun i j ↦ if i = m ∧ j = k then δ else p.connWeight i j
  inputWeight := p.inputWeight
  bias := p.bias

lemma PLRNN.withConnWeightEntry_def {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) :
    p.withConnWeightEntry m k δ =
      { autoDiag := p.autoDiag
        connWeight := Matrix.of fun i j ↦ if i = m ∧ j = k then δ else p.connWeight i j
        inputWeight := p.inputWeight
        bias := p.bias } :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_autoDiag {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) :
    (p.withConnWeightEntry m k δ).autoDiag = p.autoDiag :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_connWeight {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ)
    (i j : Fin M) :
    (p.withConnWeightEntry m k δ).connWeight i j =
      if i = m ∧ j = k then δ else p.connWeight i j :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_inputWeight {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) :
    (p.withConnWeightEntry m k δ).inputWeight = p.inputWeight :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_bias {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) :
    (p.withConnWeightEntry m k δ).bias = p.bias :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_autoMatrix {N M : ℕ} (p : PLRNN N M) (m k : Fin M) (δ : ℝ) :
    (p.withConnWeightEntry m k δ).autoMatrix = p.autoMatrix :=
  rfl

@[simp, grind =]
lemma PLRNN.withConnWeightEntry_self {N M : ℕ} (p : PLRNN N M) (m k : Fin M) :
    p.withConnWeightEntry m k (p.connWeight m k) = p := by
  refine PLRNN.ext rfl ?_ rfl rfl
  ext i j
  by_cases h : i = m ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- Perturb the `m`-th entry of `p.bias` to `δ` in a `PLRNN`. -/
@[expose]
def PLRNN.withBiasEntry {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) : PLRNN N M where
  autoDiag := p.autoDiag
  connWeight := p.connWeight
  inputWeight := p.inputWeight
  bias := fun i ↦ if i = m then δ else p.bias i

lemma PLRNN.withBiasEntry_def {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) :
    p.withBiasEntry m δ =
      { autoDiag := p.autoDiag
        connWeight := p.connWeight
        inputWeight := p.inputWeight
        bias := fun i ↦ if i = m then δ else p.bias i } :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_autoDiag {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) :
    (p.withBiasEntry m δ).autoDiag = p.autoDiag :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_connWeight {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) :
    (p.withBiasEntry m δ).connWeight = p.connWeight :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_inputWeight {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) :
    (p.withBiasEntry m δ).inputWeight = p.inputWeight :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_bias {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) (i : Fin M) :
    (p.withBiasEntry m δ).bias i = if i = m then δ else p.bias i :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_autoMatrix {N M : ℕ} (p : PLRNN N M) (m : Fin M) (δ : ℝ) :
    (p.withBiasEntry m δ).autoMatrix = p.autoMatrix :=
  rfl

@[simp, grind =]
lemma PLRNN.withBiasEntry_self {N M : ℕ} (p : PLRNN N M) (m : Fin M) :
    p.withBiasEntry m (p.bias m) = p := by
  rcases p with ⟨a, cw, iw, b⟩
  refine PLRNN.ext rfl rfl rfl ?_
  ext i
  by_cases him : i = m
  · subst him; simp
  · simp [him]

/-- Explicit single-step perturbation identity when replacing `(m, k)` of `p.connWeight` by `δ`. -/
theorem PLRNN.step_withConnWeightEntry_eq {N M : ℕ} (p : PLRNN N M)
    (m k : Fin M) (δ : ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    (p.withConnWeightEntry m k δ).step s z =
      p.step s z + ((δ - p.connWeight m k) * NeuralNetwork.relu (z k)) •
        EuclideanSpace.single m (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_
  have hsymm : ∀ (v : Fin M → ℝ) (j : Fin M),
      ((EuclideanSpace.equiv (Fin M) ℝ).symm v).ofLp j = v j :=
    fun _ _ ↦ rfl
  simp only [PLRNN.step_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, toEuclideanCLM_eq_symm_mulVec,
    vecAct_def, NeuralNetwork.multidimAct_def, hsymm, withConnWeightEntry_autoMatrix,
    withConnWeightEntry_inputWeight, withConnWeightEntry_bias]
  by_cases him : i = m
  · subst him
    simp only [↓reduceIte, mul_one]
    have hsum :
        (∑ j : Fin M, (if j = k then δ else p.connWeight i j) * NeuralNetwork.relu (z.ofLp j)) =
          (∑ j : Fin M, p.connWeight i j * NeuralNetwork.relu (z.ofLp j)) +
            (δ - p.connWeight i k) * NeuralNetwork.relu (z k) := by
      rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ (if j = k then δ else p.connWeight i j) * NeuralNetwork.relu (z.ofLp j))
          (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ p.connWeight i j * NeuralNetwork.relu (z.ofLp j)) (Finset.mem_univ k)]
      have hrest :
          ∑ j ∈ Finset.univ.erase k,
              (if j = k then δ else p.connWeight i j) * NeuralNetwork.relu (z.ofLp j) =
            ∑ j ∈ Finset.univ.erase k, p.connWeight i j * NeuralNetwork.relu (z.ofLp j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [↓reduceIte]
      change δ * NeuralNetwork.relu (z k) + _ =
        p.connWeight i k * NeuralNetwork.relu (z k) + _ +
          (δ - p.connWeight i k) * NeuralNetwork.relu (z k)
      ring
    simp only [Matrix.mulVec, dotProduct, withConnWeightEntry_connWeight, true_and, hsymm]
    rw [hsum]
    ring
  · simp only [him, Matrix.mulVec, dotProduct, withConnWeightEntry_connWeight, false_and,
      ↓reduceIte, mul_zero, add_zero]

/-- Explicit single-step perturbation identity when replacing entry `m` of `p.bias` by `δ`. -/
theorem PLRNN.step_withBiasEntry_eq {N M : ℕ} (p : PLRNN N M)
    (m : Fin M) (δ : ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    (p.withBiasEntry m δ).step s z =
      p.step s z + (δ - p.bias m) • EuclideanSpace.single m (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_
  have hsymm : ∀ (v : Fin M → ℝ) (j : Fin M),
      ((EuclideanSpace.equiv (Fin M) ℝ).symm v).ofLp j = v j :=
    fun _ _ ↦ rfl
  simp only [PLRNN.step_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, toEuclideanCLM_eq_symm_mulVec, hsymm,
    withBiasEntry_autoMatrix, withBiasEntry_connWeight, withBiasEntry_inputWeight]
  by_cases him : i = m
  · subst him; simp; ring
  · simp [him]

private lemma hasDerivAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt NeuralNetwork.relu (if 0 < x then 1 else 0) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : NeuralNetwork.relu =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
        rw [NeuralNetwork.relu_def, max_eq_right (le_of_lt hy)]
    simpa [not_lt.mpr hlt.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : NeuralNetwork.relu =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
        rw [NeuralNetwork.relu_def, max_eq_left (le_of_lt hy)]; rfl
    simpa [hgt] using (hasDerivAt_id x).congr_of_eventuallyEq hev

/-- Joint Fréchet derivative of `(δ, z) ↦ (p.withConnWeightEntry m k δ).step s z` away from
switching hyperplanes (`∀ i, z i ≠ 0`), proving the PLRNN immediate derivative
`∂^+ z / ∂w_{mk} = (d_k(z) z_k) e_m` (Appendix A.1.3, line 1166). -/
theorem PLRNN.hasFDerivAt_withConnWeightEntry {N M : ℕ} (p : PLRNN N M)
    (m k : Fin M) (s : Fin N → ℝ) {z : EuclideanSpace ℝ (Fin M)} (hz : ∀ i : Fin M, z i ≠ 0) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (p.withConnWeightEntry m k q.1).step s q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          ((activeIndicator z k * z k) • EuclideanSpace.single m (1 : ℝ))).coprod
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)))
      (p.connWeight m k, z) := by
  have hsnd : HasFDerivAt (Prod.snd : ℝ × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) (p.connWeight m k, z) :=
    hasFDerivAt_snd
  have hrelu_z : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ NeuralNetwork.relu (q.2 k))
      (((if 0 < z k then (1 : ℝ) else 0) • (EuclideanSpace.proj (𝕜 := ℝ) k)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M)))) (p.connWeight m k, z) := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦ NeuralNetwork.relu (w k))
        ((if 0 < z k then (1 : ℝ) else 0) • (EuclideanSpace.proj (𝕜 := ℝ) k)) z := by
      have hr := (hasDerivAt_relu_of_ne_zero (hz k)).hasFDerivAt.comp z
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      have hd : ContinuousLinearMap.toSpanSingleton ℝ (if 0 < z k then (1 : ℝ) else 0) ∘SL
          EuclideanSpace.proj (𝕜 := ℝ) k =
          (if 0 < z k then (1 : ℝ) else 0) • EuclideanSpace.proj (𝕜 := ℝ) k := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        split_ifs <;> simp
      rwa [hd] at hr
    exact h1.comp (p.connWeight m k, z) hsnd
  have hmul : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (q.1 - p.connWeight m k) * NeuralNetwork.relu (q.2 k))
      (NeuralNetwork.relu (z k) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M)))
      (p.connWeight m k, z) := by
    have ha : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ q.1 - p.connWeight m k)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))) (p.connWeight m k, z) :=
      hasFDerivAt_fst.sub_const (p.connWeight m k)
    simpa [sub_self, zero_smul, add_zero, mul_comm] using ha.fun_mul hrelu_z
  have hsmul : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦
        ((q.1 - p.connWeight m k) * NeuralNetwork.relu (q.2 k)) • EuclideanSpace.single m (1 : ℝ))
      ((NeuralNetwork.relu (z k) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
        (EuclideanSpace.single m (1 : ℝ))) (p.connWeight m k, z) :=
    hmul.smul_const (EuclideanSpace.single m (1 : ℝ))
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (p.withConnWeightEntry m k q.1).step s q.2) =
      fun q ↦ p.step s q.2 +
        ((q.1 - p.connWeight m k) * NeuralNetwork.relu (q.2 k)) •
          EuclideanSpace.single m (1 : ℝ) := by
    ext q i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i)
      (p.step_withConnWeightEntry_eq m k q.1 s q.2)
  rw [heq]
  have hstep := (p.hasFDerivAt_step_of_ne_zero s hz).comp (p.connWeight m k, z) hsnd
  have hd :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) +
        (NeuralNetwork.relu (z k) •
            ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
          (EuclideanSpace.single m (1 : ℝ)) =
        (ContinuousLinearMap.toSpanSingleton ℝ
            ((activeIndicator z k * z k) • EuclideanSpace.single m (1 : ℝ))).coprod
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)) := by
    refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.add_apply, PiLp.smul_apply,
      relu_eq_activeIndicator_mul, activeIndicator_apply, EuclideanSpace.single, PiLp.single_apply]
    by_cases him : i = m <;> by_cases hzk : 0 < z k <;>
      simp [him, hzk, mul_comm, add_comm]
  rw [← hd]
  exact hstep.add hsmul

/-- Joint Fréchet derivative of `(δ, z) ↦ (p.withBiasEntry m δ).step s z` away from switching
hyperplanes (`∀ i, z i ≠ 0`). -/
theorem PLRNN.hasFDerivAt_withBiasEntry {N M : ℕ} (p : PLRNN N M)
    (m : Fin M) (s : Fin N → ℝ) {z : EuclideanSpace ℝ (Fin M)} (hz : ∀ i : Fin M, z i ≠ 0) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (p.withBiasEntry m q.1).step s q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single m (1 : ℝ))).coprod
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)))
      (p.bias m, z) := by
  have hsnd : HasFDerivAt (Prod.snd : ℝ × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) (p.bias m, z) :=
    hasFDerivAt_snd
  have hsmul : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (q.1 - p.bias m) • EuclideanSpace.single m (1 : ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
        (EuclideanSpace.single m (1 : ℝ))) (p.bias m, z) :=
    (hasFDerivAt_fst.sub_const (p.bias m)).smul_const (EuclideanSpace.single m (1 : ℝ))
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin M) ↦ (p.withBiasEntry m q.1).step s q.2) =
      fun q ↦ p.step s q.2 + (q.1 - p.bias m) • EuclideanSpace.single m (1 : ℝ) := by
    ext q i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) (p.step_withBiasEntry_eq m q.1 s q.2)
  rw [heq]
  have hstep := (p.hasFDerivAt_step_of_ne_zero s hz).comp (p.bias m, z) hsnd
  have hd :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin M))) +
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin M))).smulRight
          (EuclideanSpace.single m (1 : ℝ)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single m (1 : ℝ))).coprod
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)) := by
    refine ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ PiLp.ext fun i ↦ ?_
    simp [add_comm]
  rw [← hd]
  exact hstep.add hsmul

/-- Two-step block-matrix Jacobian identity Eqs. (41)--(46) (lines
1273--1292) for `Fin M ⊕ Fin M` states `(h, c)` of an LSTM. -/
theorem fromBlocks_mul_twoStep {M : ℕ}
    (Jhh₂ Jhc₂ Jch₂ Jcc₂ Jhh₁ Jhc₁ Jch₁ Jcc₁ : Matrix (Fin M) (Fin M) ℝ) :
    Matrix.fromBlocks Jhh₂ Jhc₂ Jch₂ Jcc₂ * Matrix.fromBlocks Jhh₁ Jhc₁ Jch₁ Jcc₁ =
      Matrix.fromBlocks
        (Jhh₂ * Jhh₁ + Jhc₂ * Jch₁) (Jhh₂ * Jhc₁ + Jhc₂ * Jcc₁)
        (Jch₂ * Jhh₁ + Jcc₂ * Jch₁) (Jch₂ * Jhc₁ + Jcc₂ * Jcc₁) :=
  Matrix.fromBlocks_multiply Jhh₂ Jhc₂ Jch₂ Jcc₂ Jhh₁ Jhc₁ Jch₁ Jcc₁

/-- Iterated Fréchet derivative of `lstmVecStep cell s` as a block Jacobian product
`matProd J n` on `EuclideanSpace ℝ (Fin M ⊕ Fin M)` (Eq. (46), line 1297). -/
theorem lstm_blockMatrix_fderiv_iterate {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    (s : Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (n : ℕ) :
    fderiv ℝ ((lstmVecStep cell s)^[n]) z₀ =
      Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)
        (matProd (fun k ↦ (Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)).symm
          (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀))) n) := by
  have hdiff : ∀ k < n, DifferentiableAt ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀) :=
    fun k _ ↦ (contDiff_lstmVecStep cell (k := 1) s).differentiable (by simp) _
  rw [fderiv_iterate_eq_clmProd (lstmVecStep cell s) z₀ n hdiff, toEuclideanCLM_matProd]
  congr 1
  funext k
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀)) x =
    Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)
      ((Matrix.toEuclideanCLM (n := Fin M ⊕ Fin M) (𝕜 := ℝ)).symm
        (fderiv ℝ (lstmVecStep cell s) ((lstmVecStep cell s)^[k] z₀))) x
  simp

/-- Continuous linear projection `z = (h, c) ↦ h` (`∂h_t / ∂z_t` in Eq. (38),
line 1230) from `EuclideanSpace ℝ (Fin M ⊕ Fin M)` onto `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def lstmHiddenProj (M : ℕ) :
    EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  ((EuclideanSpace.equiv (Fin M) ℝ).symm :
    (Fin M → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin M)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (Fin M → ℝ) (Fin M → ℝ)).comp
      (lstmPairEquiv M).toContinuousLinearMap)

@[simp, grind =]
lemma lstmHiddenProj_apply {M : ℕ} (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (i : Fin M) :
    lstmHiddenProj M z i = z (Sum.inl i) := by
  rfl

/-- LSTM hidden-state BPTT step-loss gradient chain rule Eq. (38) (`neurips_2022.tex`
lines 1228--1233): when step loss `L_h` depends on the hidden component `h_t = lstmHiddenProj M
z_t`, `∂L_t / ∂θ` expands into `(∂L_t / ∂h_t) ∘ (∂h_t / ∂z_t) ∘ ∑_r (∂z_t / ∂z_r) (∂^+ z_r /
∂θ)`. -/
theorem hasFDerivAt_lstmHiddenStepLoss {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {M : ℕ} (L_h : EuclideanSpace ℝ (Fin M) → ℝ)
    (F : ℕ → Θ → EuclideanSpace ℝ (Fin M ⊕ Fin M) → EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (θ : Θ) (t : ℕ)
    (Dθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (Dz : ℕ → EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (DL_h : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    (hF : ∀ k < t + 1, HasFDerivAt (fun p : Θ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ F k p.1 p.2)
      ((Dθ k).coprod (Dz k)) (θ, paramOrbit F z₀ θ k))
    (hL : HasFDerivAt L_h DL_h (lstmHiddenProj M (paramOrbit F z₀ θ (t + 1)))) :
    HasFDerivAt (fun θ' ↦ L_h (lstmHiddenProj M (paramOrbit F z₀ θ' (t + 1))))
      (DL_h.comp ((lstmHiddenProj M).comp (Dθ t)) +
        ∑ r ∈ Finset.range t,
          DL_h.comp ((lstmHiddenProj M).comp ((clmSubProd Dz (r + 1) (t + 1)).comp (Dθ r)))) θ := by
  have horb := hasFDerivAt_paramOrbit F z₀ θ Dθ Dz (t + 1) hF
  rw [bpttTangent_eq_sum] at horb
  have hcomp : HasFDerivAt (L_h ∘ lstmHiddenProj M ∘ fun θ' ↦ paramOrbit F z₀ θ' (t + 1))
      (DL_h.comp ((lstmHiddenProj M).comp
        (Dθ t + ∑ r ∈ Finset.range t, (clmSubProd Dz (r + 1) (t + 1)).comp (Dθ r)))) θ :=
    hL.comp θ ((lstmHiddenProj M).hasFDerivAt.comp θ horb)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  simp

end ArchitecturalDerivatives

/-! ### Top Lyapunov Exponent, Predictability Time, and Furstenberg--Kesten Bridge -/

section LyapunovDefinitions

/-- Orbit-level convergence of the normalized log Jacobian norm `Real.log ‖matProd J n‖ / n`
to `lam`, guarded against `Real.log 0 = 0` by `∀ᶠ n in atTop, 0 < ‖matProd J n‖`
(Eq. (4), line 275). -/
@[expose]
def HasTopLyapunovExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < ‖matProd J n‖) ∧
    Tendsto (fun n : ℕ ↦ Real.log ‖matProd J n‖ / (n : ℝ)) atTop (𝓝 lam)

lemma hasTopLyapunovExp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (lam : ℝ) :
    HasTopLyapunovExp J lam =
      ((∀ᶠ n in atTop, 0 < ‖matProd J n‖) ∧
        Tendsto (fun n : ℕ ↦ Real.log ‖matProd J n‖ / (n : ℝ)) atTop (𝓝 lam)) := by
  rfl

lemma hasTopLyapunovExp_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ → Matrix ι ι ℝ} {lam : ℝ} :
    HasTopLyapunovExp J lam ↔
      (∀ᶠ n in atTop, 0 < ‖matProd J n‖) ∧
        Tendsto (fun n : ℕ ↦ Real.log ‖matProd J n‖ / (n : ℝ)) atTop (𝓝 lam) := by
  exact Iff.rfl

/-- Coordinate-free continuous-linear-operator version of `HasTopLyapunovExp` on any normed
real vector space `E`. -/
@[expose]
def HasTopLyapunovExpCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ → E →L[ℝ] E) (lam : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < ‖clmProd J n‖) ∧
    Tendsto (fun n : ℕ ↦ Real.log ‖clmProd J n‖ / (n : ℝ)) atTop (𝓝 lam)

lemma hasTopLyapunovExpCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ → E →L[ℝ] E) (lam : ℝ) :
    HasTopLyapunovExpCLM J lam =
      ((∀ᶠ n in atTop, 0 < ‖clmProd J n‖) ∧
        Tendsto (fun n : ℕ ↦ Real.log ‖clmProd J n‖ / (n : ℝ)) atTop (𝓝 lam)) := by
  rfl

lemma hasTopLyapunovExpCLM_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℕ → E →L[ℝ] E} {lam : ℝ} :
    HasTopLyapunovExpCLM J lam ↔
      (∀ᶠ n in atTop, 0 < ‖clmProd J n‖) ∧
        Tendsto (fun n : ℕ ↦ Real.log ‖clmProd J n‖ / (n : ℝ)) atTop (𝓝 lam) := by
  exact Iff.rfl

/-- Bridge: `HasTopLyapunovExp J lam` holds if and only if `HasTopLyapunovExpCLM` holds for
`fun k ↦ Matrix.toEuclideanCLM (J k)`. -/
theorem hasTopLyapunovExp_iff_clm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ → Matrix ι ι ℝ} {lam : ℝ} :
    HasTopLyapunovExp J lam ↔
      HasTopLyapunovExpCLM (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)) lam := by
  simp only [HasTopLyapunovExp, HasTopLyapunovExpCLM, ← toEuclideanCLM_matProd,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- Predictability time `τ_pred = ln 2 / λ_max` (Eq. (18), line 715). -/
noncomputable def predictabilityTime (lam : ℝ) : ℝ :=
  Real.log 2 / lam

lemma predictabilityTime_def (lam : ℝ) : predictabilityTime lam = Real.log 2 / lam := by rfl

lemma predictabilityTime_pos {lam : ℝ} (hlam : 0 < lam) : 0 < predictabilityTime lam :=
  div_pos (Real.log_pos (by norm_num)) hlam

/-- Bridge between `clmProd` along an orbit of `T : Ω → Ω` and `MeasureTheory.operatorCocycle`
from `PaperLib.Probability.Ergodic.LyapunovExponent`. -/
theorem clmProd_eq_operatorCocycle {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Ω → Ω) (A : Ω → E ≃L[ℝ] E) (n : ℕ) (ω : Ω) :
    clmProd (fun k ↦ (A (T^[k] ω) : E →L[ℝ] E)) n = operatorCocycle T A n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [clmProd_succ, operatorCocycle_succ, ih]

/-- **Furstenberg--Kesten / Oseledets top Lyapunov exponent existence (`μ`-a.e.)**: for an
ergodic `T`-invariant probability measure `μ` and an invertible Jacobian cocycle `A` satisfying
`AEStronglyMeasurable` and `L¹(μ)` integrability of `log ‖A‖` and `log ‖A⁻¹‖`, `μ`-almost every
orbit has top Lyapunov exponent equal to `subadditiveConstant (logOperatorCocycle T A) μ`. -/
theorem ergodic_ae_hasTopLyapunovExpCLM {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {T : Ω → Ω} (hT : Ergodic T μ) {A : Ω → E ≃L[ℝ] E}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : E →L[ℝ] E)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : E →L[ℝ] E)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : E →L[ℝ] E)‖) μ) :
    ∀ᵐ ω ∂μ, HasTopLyapunovExpCLM (fun k ↦ (A (T^[k] ω) : E →L[ℝ] E))
      (subadditiveConstant (logOperatorCocycle T A) μ) := by
  have hae := hT.ae_tendsto_logOperatorCocycle_div_subadditiveConstant hA hint_A hint_symm
  filter_upwards [hae] with ω hω
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, ?_⟩
  · rw [clmProd_eq_operatorCocycle]
    exact norm_operatorCocycle_pos T A n ω
  · simpa only [clmProd_eq_operatorCocycle, logOperatorCocycle_def] using hω

end LyapunovDefinitions

end Papers.arxiv_2110_07238
