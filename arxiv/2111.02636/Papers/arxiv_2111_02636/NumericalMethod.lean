module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02636.Defs
public import Papers.arxiv_2111_02636.Examples
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3: Deep Neural Network Numerical Algorithms for Stochastic Hamiltonian Systems

Formalizes the time partition, Euler-Maruyama scheme, shared-parameter neural networks
(`IsPaperArchNet`), Algorithm 1 (Case 1), Algorithm 2 (Case 2 via `dualPreFunc`), loss
equivalences, and a joint non-vacuity witness from Section 3 (`\label{sec:nemrical_method}`,
`L560-822`, `L1142-1143`, Figure `Network_Algo1`) of `arXiv:2111.02636v2`.
-/

public section

noncomputable section

open Finset TauCeti
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 1. Time Partition (`L571-579`) -/

/-- Strictly increasing partition `0 = t₀ < t₁ < ... < t_N = T` of `[0, T]` with `N ≥ 1`. -/
structure TimePartition (T : ℝ≥0) where
  /-- Number of time steps `N ≥ 1`. -/
  steps : ℕ
  steps_pos : 0 < steps
  /-- Increasing partition nodes `0 = t₀ < t₁ < ... < t_N = T`. -/
  nodes : Fin (steps + 1) → ℝ≥0
  node_zero : nodes 0 = 0
  node_last : nodes (Fin.last steps) = T
  strictMono_nodes : StrictMono nodes

/-- Step size `Δt_i = t_{i+1} - t_i` on subinterval `i : Fin π.steps`. -/
def TimePartition.dt {T : ℝ≥0} (π : TimePartition T) (i : Fin π.steps) : ℝ≥0 :=
  π.nodes i.succ - π.nodes i.castSucc

theorem TimePartition.dt_def {T : ℝ≥0} (π : TimePartition T) :
    π.dt = fun i ↦ π.nodes i.succ - π.nodes i.castSucc := by rfl
@[simp] theorem TimePartition.dt_apply {T : ℝ≥0} (π : TimePartition T) (i : Fin π.steps) :
    π.dt i = π.nodes i.succ - π.nodes i.castSucc := by rfl
theorem TimePartition.dt_pos {T : ℝ≥0} (π : TimePartition T) (i : Fin π.steps) : 0 < π.dt i :=
  tsub_pos_of_lt (π.strictMono_nodes i.castSucc_lt_succ)

private lemma fin_sum_sub_telescope :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ), ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, _ => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (fun i : Fin (N + 1) ↦ f i.castSucc)
    change (∑ i : Fin N, (f i.succ.castSucc - f i.castSucc.castSucc)) =
      f (Fin.last N).castSucc - f 0 at ih
    change (∑ i : Fin N, (f i.succ.castSucc - f i.castSucc.castSucc)) +
      (f (Fin.last (N + 1)) - f (Fin.last N).castSucc) = f (Fin.last (N + 1)) - f 0; linarith

/-- The step sizes `Δt_i` sum to `T`. -/
theorem TimePartition.sum_dt {T : ℝ≥0} (π : TimePartition T) : ∑ i : Fin π.steps, π.dt i = T := by
  apply NNReal.coe_injective; rw [NNReal.coe_sum]
  have hcoe : (∑ i : Fin π.steps, (π.dt i : ℝ)) =
      ∑ i : Fin π.steps, ((π.nodes i.succ : ℝ) - (π.nodes i.castSucc : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [TimePartition.dt_apply, NNReal.coe_sub (π.strictMono_nodes.monotone i.castSucc_le_succ)]
  rw [hcoe, fin_sum_sub_telescope (fun k ↦ (π.nodes k : ℝ)), π.node_last, π.node_zero,
    NNReal.coe_zero, sub_zero]

/-- Maximum step size `δ = max_i Δt_i` of the time partition. -/
def TimePartition.meshSize {T : ℝ≥0} (π : TimePartition T) : ℝ≥0 :=
  Finset.univ.sup' ⟨⟨0, π.steps_pos⟩, Finset.mem_univ _⟩ π.dt

theorem TimePartition.dt_le_meshSize {T : ℝ≥0} (π : TimePartition T) (i : Fin π.steps) :
    π.dt i ≤ π.meshSize := Finset.le_sup' π.dt (Finset.mem_univ i)
theorem TimePartition.meshSize_pos {T : ℝ≥0} (π : TimePartition T) : 0 < π.meshSize :=
  lt_of_lt_of_le (π.dt_pos ⟨0, π.steps_pos⟩) (π.dt_le_meshSize ⟨0, π.steps_pos⟩)

/-- Uniform partition of `[0, T]` (`T > 0`) into `N > 0` subintervals of width `T / N`. -/
@[expose] def uniformPartition {T : ℝ≥0} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    TimePartition T where
  steps := N
  steps_pos := hN
  nodes k := ((k : ℕ) : ℝ≥0) / (N : ℝ≥0) * T
  node_zero := by simp
  node_last := by rw [Fin.val_last, div_self (by positivity), one_mul]
  strictMono_nodes i j hij := mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) (Nat.cast_pos.mpr hN)) hT

@[simp] theorem uniformPartition_steps {T : ℝ≥0} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (uniformPartition hT N hN).steps = N := rfl
@[simp] theorem uniformPartition_dt {T : ℝ≥0} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformPartition hT N hN).dt i = T / (N : ℝ≥0) := by
  change (((i.val + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0) * T) - ((i.val : ℝ≥0) / (N : ℝ≥0) * T) = _
  apply NNReal.coe_injective
  rw [NNReal.coe_sub (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)) T.coe_nonneg)]
  push_cast; ring

/-! ### 2. Euler-Maruyama Scheme (`\eqref{eq:discrete_scheme_two_linear}`,
`\eqref{eq:discrete_cost}`, `\eqref{eq:Y_formulation_para}`) -/

/-- Multiply diffusion `v : MatrixSpace n d` by increment `dB : Fin d → ℝ` columnwise. -/
def applyDiff {n d : ℕ} (v : MatrixSpace n d) (dB : Fin d → ℝ) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin d, v.ofLp (i, j) * dB j

theorem applyDiff_def {n d : ℕ} : (applyDiff : MatrixSpace n d → (Fin d → ℝ) → State n) =
    fun v dB ↦ WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin d, v.ofLp (i, j) * dB j := by rfl
@[simp] theorem applyDiff_ofLp {n d : ℕ} (v : MatrixSpace n d) (dB : Fin d → ℝ) (i : Fin n) :
    (applyDiff v dB).ofLp i = ∑ j : Fin d, v.ofLp (i, j) * dB j := by rfl

/-- Cauchy-Schwarz norm bound `‖applyDiff v dB‖ ≤ ‖v‖ * ‖WithLp.toLp 2 dB‖`. -/
theorem norm_applyDiff_le {n d : ℕ} (v : MatrixSpace n d) (dB : Fin d → ℝ) :
    ‖applyDiff v dB‖ ≤ ‖v‖ * ‖(WithLp.toLp 2 dB : State d)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 fun j : Fin d ↦ v.ofLp (i, j) : State d)
    (WithLp.toLp 2 dB : State d)
  have hsq := sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (norm_nonneg _))).symm)
  rw [PiLp.inner_apply] at hsq
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, applyDiff_ofLp,
    mul_pow, EuclideanSpace.norm_sq_eq] at hsq ⊢
  simpa only [mul_comm (dB _)] using hsq

section EulerMaruyama
variable {T : ℝ≥0} {n d M : ℕ} (π : TimePartition T) (a : State n)
  (u : Fin π.steps → State n → State n) (v : Fin π.steps → State n → MatrixSpace n d)
  (dB : Fin π.steps → Fin d → ℝ)

/-- Recursive Euler-Maruyama trajectory indexed by `k : ℕ` (`x_0 = a`). -/
def eulerMaruyamaState : ℕ → State n
  | 0 => a
  | i + 1 => let x := eulerMaruyamaState i
    if h : i < π.steps then x + (π.dt ⟨i, h⟩ : ℝ) • u ⟨i, h⟩ x + applyDiff (v ⟨i, h⟩ x) (dB ⟨i, h⟩)
    else x

/-- Euler-Maruyama state at partition node `i : Fin (π.steps + 1)`. -/
def eulerMaruyamaNode (i : Fin (π.steps + 1)) : State n := eulerMaruyamaState π a u v dB i.val

@[simp] theorem eulerMaruyamaNode_zero : eulerMaruyamaNode π a u v dB 0 = a := by
  dsimp [eulerMaruyamaNode, eulerMaruyamaState]
theorem eulerMaruyamaNode_succ (i : Fin π.steps) : eulerMaruyamaNode π a u v dB i.succ =
    let x := eulerMaruyamaNode π a u v dB i.castSucc
    x + (π.dt i : ℝ) • u i x + applyDiff (v i x) (dB i) := by
  simp [eulerMaruyamaNode, eulerMaruyamaState, i.isLt]

/-- Discrete Monte Carlo cost functional `\eqref{eq:discrete_cost}` over `M` sample paths. -/
def discreteCost (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ)
    (x : Fin M → Fin (π.steps + 1) → State n) (u : Fin M → Fin π.steps → State n)
    (v : Fin M → Fin π.steps → MatrixSpace n d) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M,
    ((∑ i : Fin π.steps, f (π.nodes i.castSucc) (x m i.castSucc) (u m i) (v m i) * (π.dt i : ℝ)) +
      Φ (x m (Fin.last π.steps)))

/-- Monte Carlo backward approximation `y_{t_i}^π` (`\eqref{eq:Y_formulation_para}`, Alg. 1). -/
def case1BackY (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ)
    (x : Fin M → Fin (π.steps + 1) → State n) (u : Fin M → Fin π.steps → State n)
    (v : Fin M → Fin π.steps → MatrixSpace n d) (i : Fin (π.steps + 1)) : State n :=
  (1 / (M : ℝ)) • ∑ m : Fin M,
    ((∑ j ∈ Finset.univ.filter (fun j : Fin π.steps ↦ i.val ≤ j.val), (-(π.dt j : ℝ)) •
        gradient (fun x' ↦ f (π.nodes j.castSucc) x' (u m j) (v m j)) (x m j.castSucc)) -
      phiGrad Φ (x m (Fin.last π.steps)))

@[simp] theorem case1BackY_last (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ)
    (Φ : State n → ℝ) (x : Fin M → Fin (π.steps + 1) → State n) (u : Fin M → Fin π.steps → State n)
    (v : Fin M → Fin π.steps → MatrixSpace n d) :
    case1BackY π f Φ x u v (Fin.last π.steps) =
      (1 / (M : ℝ)) • ∑ m : Fin M, -phiGrad Φ (x m (Fin.last π.steps)) := by
  simp [case1BackY, Finset.filter_eq_empty_iff.mpr fun (j : Fin π.steps) _ ↦ Nat.not_le.mpr j.isLt]

end EulerMaruyama

/-! ### 3. Neural Network Carriers on `NeuralNetwork.ANN` (`L595-636`, `L731-733`) -/

/-- Pack time `t : ℝ≥0` and state `x : State n` into `Fin (n + 1) → ℝ`. -/
def stateTimeInput {n : ℕ} (t : ℝ≥0) (x : State n) : Fin (n + 1) → ℝ := Fin.cons (t : ℝ) x.ofLp

theorem stateTimeInput_def {n : ℕ} (t : ℝ≥0) (x : State n) :
    stateTimeInput t x = Fin.cons (t : ℝ) x.ofLp := by rfl
@[simp] theorem stateTimeInput_zero {n : ℕ} (t : ℝ≥0) (x : State n) :
    stateTimeInput t x 0 = (t : ℝ) := by rfl
@[simp] theorem stateTimeInput_succ {n : ℕ} (t : ℝ≥0) (x : State n) (i : Fin n) :
    stateTimeInput t x i.succ = x.ofLp i := by rfl
theorem continuous_stateTimeInput {n : ℕ} :
    Continuous (fun p : ℝ≥0 × State n ↦ stateTimeInput p.1 p.2) :=
  continuous_pi fun i ↦ Fin.cases (NNReal.continuous_coe.comp continuous_fst)
    (fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd) i
theorem lipschitzWith_stateTimeInput {n : ℕ} (t : ℝ≥0) :
    LipschitzWith 1 (stateTimeInput t : State n → Fin (n + 1) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  refine Fin.cases (by simp) fun j ↦ ?_
  simp only [stateTimeInput_succ, Real.dist_eq, ← PiLp.sub_apply]
  exact (PiLp.norm_apply_le (x - y) j).trans_eq (dist_eq_norm x y).symm

/-- Flat parameter index type for a depth-`L` neural network with layer dimensions `dims`. -/
abbrev ArchParamIdx (L : ℕ) (dims : Fin (L + 1) → ℕ) : Type :=
  Σ k : Fin L, (Fin (dims k.succ) × Fin (dims k.castSucc)) ⊕ Fin (dims k.succ)

private def annChainOfParams :
    {m : ℕ} → (dims : Fin (m + 2) → ℕ) → (ArchParamIdx (m + 1) dims → ℝ) →
      NeuralNetwork.ANNChain (dims 0) (dims (Fin.last (m + 1)))
  | 0, _, θ => NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun i j ↦ θ ⟨0, Sum.inl (i, j)⟩, fun i ↦ θ ⟨0, Sum.inr i⟩⟩
  | _ + 1, dims, θ => NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i j ↦ θ ⟨0, Sum.inl (i, j)⟩, fun i ↦ θ ⟨0, Sum.inr i⟩⟩
      (annChainOfParams (fun k ↦ dims k.succ) fun ⟨k, x⟩ ↦ θ ⟨k.succ, x⟩)

/-- Construct a bundled `NeuralNetwork.ANN` of architecture `dims` from parameter vector `θ`. -/
def annOfParams {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk (dims 0) (dims (Fin.last (m + 1))) (annChainOfParams dims θ)

private lemma length_annChainOfParams : ∀ {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ), (annChainOfParams dims θ).length = m + 1
  | 0, _, _ => rfl
  | _ + 1, dims, θ => by
    simp only [annChainOfParams, NeuralNetwork.ANNChain.length_cons]; rw [length_annChainOfParams]

private lemma dimAt_annChainOfParams : ∀ {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) (k : Fin (m + 2)),
    (annChainOfParams dims θ).dimAt k.val = dims k
  | 0, dims, θ, k => by fin_cases k <;> rfl
  | _ + 1, dims, θ, k => Fin.cases rfl
      (fun j ↦ dimAt_annChainOfParams (fun r ↦ dims r.succ) _ j) k

@[simp] theorem inDim_annOfParams {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) : (annOfParams dims θ).inDim = dims 0 := by
  dsimp [annOfParams]
@[simp] theorem outDim_annOfParams {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) :
    (annOfParams dims θ).outDim = dims (Fin.last (m + 1)) := by dsimp [annOfParams]
@[simp] theorem length_annOfParams {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) : (annOfParams dims θ).length = m + 1 :=
  length_annChainOfParams dims θ
@[simp] theorem dimAt_annOfParams {m : ℕ} (dims : Fin (m + 2) → ℕ)
    (θ : ArchParamIdx (m + 1) dims → ℝ) (k : Fin (m + 2)) :
    (annOfParams dims θ).dimAt k.val = dims k := dimAt_annChainOfParams dims θ k

/-- Dimension profile `![inD, hidW, hidW, hidW, outD]` for the 4-layer paper networks. -/
@[expose] def paperArchDims (inD outD hidW : ℕ) : Fin 5 → ℕ := ![inD, hidW, hidW, hidW, outD]

/-- Paper architecture predicate (`L633-636`, `L731-733`). -/
def IsPaperArchNet (n outD : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.inDim = n + 1 ∧ Φ.outDim = outD ∧ Φ.length = 4 ∧
    Φ.dimAt 1 = n + 10 ∧ Φ.dimAt 2 = n + 10 ∧ Φ.dimAt 3 = n + 10

@[simp] theorem isPaperArchNet_iff (n outD : ℕ) (Φ : NeuralNetwork.ANN) :
    IsPaperArchNet n outD Φ ↔ Φ.inDim = n + 1 ∧ Φ.outDim = outD ∧ Φ.length = 4 ∧
      Φ.dimAt 1 = n + 10 ∧ Φ.dimAt 2 = n + 10 ∧ Φ.dimAt 3 = n + 10 := Iff.rfl
theorem annOfParams_isPaperArchNet (n outD : ℕ)
    (θ : ArchParamIdx 4 (paperArchDims (n + 1) outD (n + 10)) → ℝ) :
    IsPaperArchNet n outD (annOfParams (paperArchDims (n + 1) outD (n + 10)) θ) :=
  ⟨inDim_annOfParams _ _, outDim_annOfParams _ _, length_annOfParams _ _,
    dimAt_annOfParams _ θ 1, dimAt_annOfParams _ θ 2, dimAt_annOfParams _ θ 3⟩
theorem exists_isPaperArchNet (n outD : ℕ) : ∃ Φ : NeuralNetwork.ANN, IsPaperArchNet n outD Φ :=
  ⟨annOfParams (paperArchDims (n + 1) outD (n + 10)) 0, annOfParams_isPaperArchNet n outD 0⟩
theorem hasPosDims_of_isPaperArchNet {n outD : ℕ} (hout : 0 < outD) {Φ : NeuralNetwork.ANN}
    (hΦ : IsPaperArchNet n outD Φ) : Φ.HasPosDims := by
  rw [Φ.hasPosDims_iff]; intro k hk; rw [hΦ.2.2.1] at hk
  rcases hΦ with ⟨hin, hout_eq, hlen, h1, h2, h3⟩
  interval_cases k <;> first | simp [Φ.dimAt_zero, hin] | omega |
    simpa [← hlen, Φ.dimAt_length, hout_eq] using hout

/-- Evaluate an ANN `(t, x) ↦ Φ(t, x) ∈ State n`. -/
def evalStateNet {n : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n) (t : ℝ≥0) (x : State n) : State n :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout (stateTimeInput t x))

/-- Evaluate an ANN `(t, x) ↦ Φ(t, x) ∈ MatrixSpace n d` via `finProdFinEquiv`. -/
def evalMatrixNet {n d : ℕ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n * d) (t : ℝ≥0) (x : State n) :
    MatrixSpace n d :=
  WithLp.toLp 2 fun p : Fin n × Fin d ↦
    Φ.realizeAt a hin hout (stateTimeInput t x) (finProdFinEquiv p)

theorem continuous_evalStateNet {n : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalStateNet Φ a hin hout p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    ((Φ.continuous_realizeAt ha hin hout).comp continuous_stateTimeInput)
theorem continuous_evalMatrixNet {n d : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n * d) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalMatrixNet Φ a hin hout p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin d ↦ ℝ)).comp (continuous_pi fun p ↦
    (continuous_apply (finProdFinEquiv p)).comp
      ((Φ.continuous_realizeAt ha hin hout).comp continuous_stateTimeInput))

private lemma lipschitzWith_affineLayer {m k : ℕ} (L : NeuralNetwork.AffineLayer m k) :
    ∃ C : ℝ≥0, LipschitzWith C L.eval := by
  let C : ℝ≥0 := Finset.univ.sup fun i : Fin k ↦ ∑ j : Fin m, ‖L.weight i j‖₊
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_⟩
  simp only [NeuralNetwork.AffineLayer.eval_apply, Real.dist_eq, add_sub_add_right_eq_sub,
    Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  have hle : ∑ j : Fin m, |L.weight i j| ≤ (C : ℝ) := by
    rw [show (∑ j : Fin m, |L.weight i j|) = ((∑ j : Fin m, ‖L.weight i j‖₊ : ℝ≥0) : ℝ) by
      simp [Real.norm_eq_abs]]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin k ↦ ∑ j : Fin m, ‖L.weight i j‖₊) (Finset.mem_univ i))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ ↦
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)))
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hle dist_nonneg))

private lemma lipschitzWith_annChain_realize {a : ℝ → ℝ} {K : ℝ≥0} (ha : LipschitzWith K a) :
    ∀ {m k : ℕ} (c : NeuralNetwork.ANNChain m k), ∃ L : ℝ≥0, LipschitzWith L (c.realize a)
  | _, _, .single layer => lipschitzWith_affineLayer layer
  | _, _, .cons (k := k') head tail => by
    obtain ⟨L_h, hL_h⟩ := lipschitzWith_affineLayer head
    obtain ⟨L_t, hL_t⟩ := lipschitzWith_annChain_realize ha tail
    have hact : LipschitzWith K (NeuralNetwork.multidimAct a (d := k')) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun i ↦
        (ha.dist_le_mul (x i) (y i)).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)
    exact ⟨L_t * (K * L_h), hL_t.comp (hact.comp hL_h)⟩

private lemma lipschitzWith_toLp_fin {ι : Type*} [Fintype ι] :
    LipschitzWith (Real.sqrt (Fintype.card ι)).toNNReal
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mpr
    (by simpa only [Real.norm_eq_abs, ← Real.dist_eq, Pi.sub_apply] using
      dist_le_pi_dist x y i)).trans (by simp)

private lemma lipschitzWith_castVec {m k : ℕ} (h : m = k) :
    LipschitzWith 1 (NeuralNetwork.castVec h) := by subst h; exact LipschitzWith.id

theorem lipschitz_evalStateNet {n : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalStateNet Φ a hin hout t) := by
  obtain ⟨L₀, hL₀⟩ := lipschitzWith_annChain_realize ha Φ.chain
  refine ⟨(Real.sqrt n).toNNReal * L₀, fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 : LipschitzWith L₀ (Φ.realize a) := hL₀
  have h2 := (lipschitzWith_toLp_fin (ι := Fin n)).comp ((lipschitzWith_castVec hout.symm).comp
    (h1.comp ((lipschitzWith_castVec hin).comp (lipschitzWith_stateTimeInput t))))
  simpa [evalStateNet, NeuralNetwork.ANN.realizeAt_def, mul_one, one_mul, Fintype.card_fin] using
    h2.dist_le_mul x y

theorem lipschitz_evalMatrixNet {n d : ℕ} (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (hin : Φ.inDim = n + 1) (hout : Φ.outDim = n * d) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalMatrixNet Φ a hin hout t) := by
  obtain ⟨L₀, hL₀⟩ := lipschitzWith_annChain_realize ha Φ.chain
  have hreidx : LipschitzWith 1 (fun z : Fin (n * d) → ℝ ↦ fun p : Fin n × Fin d ↦
      z (finProdFinEquiv p)) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    exact fun p ↦ dist_le_pi_dist x y (finProdFinEquiv p)
  refine ⟨(Real.sqrt (Fintype.card (Fin n × Fin d))).toNNReal * L₀, fun t ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 : LipschitzWith L₀ (Φ.realize a) := hL₀
  have h2 := (lipschitzWith_toLp_fin (ι := Fin n × Fin d)).comp (hreidx.comp
    ((lipschitzWith_castVec hout.symm).comp
      (h1.comp ((lipschitzWith_castVec hin).comp (lipschitzWith_stateTimeInput t)))))
  simpa [evalMatrixNet, NeuralNetwork.ANN.realizeAt_def, mul_one, one_mul] using
    h2.dist_le_mul x y

/-- `Real.sigmoid` is globally `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [(Real.hasDerivAt_sigmoid x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
  push_cast; nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

section NetSpecs
variable {n d : ℕ} (Φ : NeuralNetwork.ANN) (h1 : Φ.inDim = n + 1)
theorem continuous_evalStateNet_sigmoid (h2 : Φ.outDim = n) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalStateNet Φ Real.sigmoid h1 h2 p.1 p.2) :=
  continuous_evalStateNet Φ continuous_sigmoid h1 h2
theorem continuous_evalMatrixNet_sigmoid (h2 : Φ.outDim = n * d) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalMatrixNet Φ Real.sigmoid h1 h2 p.1 p.2) :=
  continuous_evalMatrixNet Φ continuous_sigmoid h1 h2
theorem continuous_evalStateNet_relu (h2 : Φ.outDim = n) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalStateNet Φ NeuralNetwork.relu h1 h2 p.1 p.2) :=
  continuous_evalStateNet Φ NeuralNetwork.continuous_relu h1 h2
theorem continuous_evalMatrixNet_relu (h2 : Φ.outDim = n * d) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalMatrixNet Φ NeuralNetwork.relu h1 h2 p.1 p.2) :=
  continuous_evalMatrixNet Φ NeuralNetwork.continuous_relu h1 h2
theorem continuous_evalStateNet_elu {α : ℝ} (h0 : 0 ≤ α) (ha : α ≤ 1) (h2 : Φ.outDim = n) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalStateNet Φ (Real.elu α) h1 h2 p.1 p.2) :=
  continuous_evalStateNet Φ (Real.lipschitzWith_one_elu h0 ha).continuous h1 h2
theorem continuous_evalMatrixNet_elu {α : ℝ} (h0 : 0 ≤ α) (ha : α ≤ 1) (h2 : Φ.outDim = n * d) :
    Continuous (fun p : ℝ≥0 × State n ↦ evalMatrixNet Φ (Real.elu α) h1 h2 p.1 p.2) :=
  continuous_evalMatrixNet Φ (Real.lipschitzWith_one_elu h0 ha).continuous h1 h2
theorem lipschitz_evalStateNet_sigmoid (h2 : Φ.outDim = n) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalStateNet Φ Real.sigmoid h1 h2 t) :=
  lipschitz_evalStateNet Φ lipschitzWith_sigmoid h1 h2
theorem lipschitz_evalMatrixNet_sigmoid (h2 : Φ.outDim = n * d) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalMatrixNet Φ Real.sigmoid h1 h2 t) :=
  lipschitz_evalMatrixNet Φ lipschitzWith_sigmoid h1 h2
theorem lipschitz_evalStateNet_relu (h2 : Φ.outDim = n) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalStateNet Φ NeuralNetwork.relu h1 h2 t) :=
  lipschitz_evalStateNet Φ NeuralNetwork.lipschitzWith_relu h1 h2
theorem lipschitz_evalMatrixNet_relu (h2 : Φ.outDim = n * d) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalMatrixNet Φ NeuralNetwork.relu h1 h2 t) :=
  lipschitz_evalMatrixNet Φ NeuralNetwork.lipschitzWith_relu h1 h2
theorem lipschitz_evalStateNet_elu {α : ℝ} (h0 : 0 ≤ α) (ha : α ≤ 1) (h2 : Φ.outDim = n) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalStateNet Φ (Real.elu α) h1 h2 t) :=
  lipschitz_evalStateNet Φ (Real.lipschitzWith_one_elu h0 ha) h1 h2
theorem lipschitz_evalMatrixNet_elu {α : ℝ} (h0 : 0 ≤ α) (ha : α ≤ 1) (h2 : Φ.outDim = n * d) :
    ∃ L : ℝ≥0, ∀ t : ℝ≥0, LipschitzWith L (evalMatrixNet Φ (Real.elu α) h1 h2 t) :=
  lipschitz_evalMatrixNet Φ (Real.lipschitzWith_one_elu h0 ha) h1 h2
end NetSpecs

/-! ### 4. Case 1 Rollout & Algorithm 1 (`\eqref{eq:discrete_cost_theta}`, Alg. 1 `L658-678`) -/

/-- Combined parameter index type for `(n + 1 → n)` and `(n + 1 → n * d)` paper networks. -/
abbrev Case1ParamIdx (n d : ℕ) : Type :=
  ArchParamIdx 4 (paperArchDims (n + 1) n (n + 10)) ⊕
    ArchParamIdx 4 (paperArchDims (n + 1) (n * d) (n + 10))

/-- State-valued paper network (`n + 1 → n`) extracted from `θ : Case1ParamIdx n d → ℝ`. -/
def case1NetU {n d : ℕ} (θ : Case1ParamIdx n d → ℝ) : NeuralNetwork.ANN :=
  annOfParams (paperArchDims (n + 1) n (n + 10)) (θ ∘ Sum.inl)

/-- Matrix-valued paper network (`n + 1 → n * d`) extracted from `θ : Case1ParamIdx n d → ℝ`. -/
def case1NetV {n d : ℕ} (θ : Case1ParamIdx n d → ℝ) : NeuralNetwork.ANN :=
  annOfParams (paperArchDims (n + 1) (n * d) (n + 10)) (θ ∘ Sum.inr)

/-- Exact Euclidean gradient of a scalar loss `L : (ι → ℝ) → ℝ` on finite index `ι`. -/
def paramGradient {ι : Type*} [Fintype ι] (L : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ :=
  (gradient (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ)).ofLp

private lemma paramGradient_eq_zero_of_isMinOn {ι : Type*} [Fintype ι] {L : (ι → ℝ) → ℝ}
    {θ : ι → ℝ} (hmin : IsMinOn L Set.univ θ) : paramGradient L θ = 0 := by
  have hloc : IsLocalMin (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ) :=
    Filter.Eventually.of_forall fun p ↦ hmin (Set.mem_univ p.ofLp)
  have hgrad : gradient (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ) = 0 := by
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  ext i; simp [paramGradient, hgrad]

section Case1
variable {T : ℝ≥0} {n d M : ℕ} (π : TimePartition T) (a : State n)
  (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (Φ : State n → ℝ) (act : ℝ → ℝ)
  (dB : Fin M → Fin π.steps → Fin d → ℝ) (cfg : Optimization.AdamParams)

/-- Feedback control `u(t_i, x) = φ_u(t_i, x; θ)` at time step `i`. -/
def case1CtrlU (θ : Case1ParamIdx n d → ℝ) (i : Fin π.steps) (x : State n) : State n :=
  evalStateNet (case1NetU θ) act rfl rfl (π.nodes i.castSucc) x

/-- Feedback control `v(t_i, x) = φ_v(t_i, x; θ)` at time step `i`. -/
def case1CtrlV (θ : Case1ParamIdx n d → ℝ) (i : Fin π.steps) (x : State n) : MatrixSpace n d :=
  evalMatrixNet (case1NetV θ) act rfl rfl (π.nodes i.castSucc) x

/-- Case 1 Monte Carlo rollout `(x, u, v)` sharing parameters `θ` across all time steps `i`. -/
def case1Rollout (θ : Case1ParamIdx n d → ℝ) :
    (Fin M → Fin (π.steps + 1) → State n) × (Fin M → Fin π.steps → State n) ×
      (Fin M → Fin π.steps → MatrixSpace n d) :=
  let x := fun m ↦ eulerMaruyamaNode π a (case1CtrlU π act θ) (case1CtrlV π act θ) (dB m)
  (x, fun m i ↦ case1CtrlU π act θ i (x m i.castSucc),
    fun m i ↦ case1CtrlV π act θ i (x m i.castSucc))

/-- Case 1 discrete objective `\eqref{eq:discrete_cost_theta}` along `case1Rollout`. -/
def case1Loss (θ : Case1ParamIdx n d → ℝ) : ℝ :=
  let r := case1Rollout π a act dB θ; discreteCost π f Φ r.1 r.2.1 r.2.2

/-- One iteration of Algorithm 1 using `Optimization.adamStep` on `case1Loss`. -/
def alg1Step (st : Optimization.AdamState (Case1ParamIdx n d)) :
    Optimization.AdamState (Case1ParamIdx n d) :=
  Optimization.adamStep cfg st (paramGradient (case1Loss π a f Φ act dB) st.params)

/-- Multi-step Algorithm 1 rollout (`l = 0 .. maxstep`, i.e. `maxstep + 1` Adam updates). -/
def alg1Loop (maxstep : ℕ) (st₀ : Optimization.AdamState (Case1ParamIdx n d)) :
    Optimization.AdamState (Case1ParamIdx n d) :=
  Optimization.adamRollout cfg (fun _ θ ↦ paramGradient (case1Loss π a f Φ act dB) θ)
    (maxstep + 1) st₀

@[simp] theorem alg1Loop_zero (st₀ : Optimization.AdamState (Case1ParamIdx n d)) :
    alg1Loop π a f Φ act dB cfg 0 st₀ = alg1Step π a f Φ act dB cfg st₀ := by
  dsimp [alg1Loop, alg1Step]
@[simp] theorem alg1Loop_succ (l : ℕ) (st₀ : Optimization.AdamState (Case1ParamIdx n d)) :
    alg1Loop π a f Φ act dB cfg (l + 1) st₀ =
      alg1Step π a f Φ act dB cfg (alg1Loop π a f Φ act dB cfg l st₀) := by
  dsimp [alg1Loop, alg1Step]
end Case1

/-! ### 5. Case 2 Rollout, Algorithm 2, and Loss Equivalences (`L680-822`, `L1142-1143`) -/

/-- Partial gradient `F_y(t, x, u, v, y, z)` of `dualPreFunc`. -/
def dualPreFunc_gradY {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) : State n :=
  gradient (fun y' ↦ dualPreFunc H t x u v y' z) y

/-- Partial gradient `F_z(t, x, u, v, y, z)` of `dualPreFunc`. -/
def dualPreFunc_gradZ {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) :
    MatrixSpace n d :=
  gradient (fun z' ↦ dualPreFunc H t x u v y z') z

/-- Partial gradient `F_x(t, x, u, v, y, z)` of `dualPreFunc`. -/
def dualPreFunc_gradX {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) : State n :=
  gradient (fun x' ↦ dualPreFunc H t x' u v y z) x

private lemma gradient_inner_left_const {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (u : G) (c : ℝ) (y : G) :
    HasGradientAt (fun y' : G ↦ ⟪y', u⟫_ℝ + c) u y := by
  have hlin : (fun y' : G ↦ ⟪y', u⟫_ℝ) = (InnerProductSpace.toDual ℝ G u : G → ℝ) :=
    funext (real_inner_comm u)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hlin ▸ (InnerProductSpace.toDual ℝ G u).hasFDerivAt).add_const c

theorem dualPreFunc_gradY_eq {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (fun y' ↦ H t (mkPhase x y' z)) y) :
    dualPreFunc_gradY H t x u v y z = u - hamGradY H t x y z := by
  have h : HasGradientAt (fun y' ↦ dualPreFunc H t x u v y' z) (u - hamGradY H t x y z) y := by
    rw [show (fun y' ↦ dualPreFunc H t x u v y' z) =
        fun y' ↦ (⟪y', u⟫_ℝ + ⟪z, v⟫_ℝ) - H t (mkPhase x y' z) from funext fun _ ↦
      dualPreFunc_apply _ _ _ _ _ _ _, hasGradientAt_iff_hasFDerivAt, map_sub, hamGradY_apply]
    exact (gradient_inner_left_const u ⟪z, v⟫_ℝ y).hasFDerivAt.sub hdiff.hasGradientAt.hasFDerivAt
  exact h.gradient

theorem dualPreFunc_gradZ_eq {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (fun z' ↦ H t (mkPhase x y z')) z) :
    dualPreFunc_gradZ H t x u v y z = v - hamGradZ H t x y z := by
  have h : HasGradientAt (fun z' ↦ dualPreFunc H t x u v y z') (v - hamGradZ H t x y z) z := by
    rw [show (fun z' ↦ dualPreFunc H t x u v y z') =
        fun z' ↦ (⟪z', v⟫_ℝ + ⟪y, u⟫_ℝ) - H t (mkPhase x y z') from funext fun _ ↦ by
      simp [dualPreFunc_apply, add_comm], hasGradientAt_iff_hasFDerivAt, map_sub, hamGradZ_apply]
    exact (gradient_inner_left_const v ⟪y, u⟫_ℝ z).hasFDerivAt.sub hdiff.hasGradientAt.hasFDerivAt
  exact h.gradient

theorem dualPreFunc_gradX_eq {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (fun x' ↦ H t (mkPhase x' y z)) x) :
    dualPreFunc_gradX H t x u v y z = -hamGradX H t x y z := by
  have h : HasGradientAt (fun x' ↦ dualPreFunc H t x' u v y z) (-hamGradX H t x y z) x := by
    rw [show (fun x' ↦ dualPreFunc H t x' u v y z) =
        fun x' ↦ (⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ) - H t (mkPhase x' y z) from funext fun _ ↦
      dualPreFunc_apply _ _ _ _ _ _ _, hasGradientAt_iff_hasFDerivAt, map_neg, hamGradX_apply,
      ← zero_sub, ← map_zero (InnerProductSpace.toDual ℝ (State n))]
    exact (hasGradientAt_const x (⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ)).hasFDerivAt.sub
      hdiff.hasGradientAt.hasFDerivAt
  exact h.gradient

section Case2
variable {T : ℝ≥0} {n d M : ℕ} (π : TimePartition T) (a : State n)
  (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ) (act : ℝ → ℝ)
  (dB : Fin M → Fin π.steps → Fin d → ℝ) (cfg : Optimization.AdamParams)

/-- Case 2 Monte Carlo rollout `((x, u, v), (y, z))` sharing `(θ_uv, θ_yz)` across `i`. -/
def case2Rollout (θ_uv θ_yz : Case1ParamIdx n d → ℝ) :
    ((Fin M → Fin (π.steps + 1) → State n) × (Fin M → Fin π.steps → State n) ×
      (Fin M → Fin π.steps → MatrixSpace n d)) ×
    ((Fin M → Fin π.steps → State n) × (Fin M → Fin π.steps → MatrixSpace n d)) :=
  let r := case1Rollout π a act dB θ_uv
  (r, (fun m i ↦ case1CtrlU π act θ_yz i (r.1 m i.castSucc),
    fun m i ↦ case1CtrlV π act θ_yz i (r.1 m i.castSucc)))

/-- Case 2 first loss function `\eqref{eq-loss-1}`. -/
def case2Loss1 (θ_uv θ_yz : Case1ParamIdx n d → ℝ) : ℝ :=
  let r := case2Rollout π a act dB θ_uv θ_yz
  (1 / (M : ℝ)) * ∑ m : Fin M, ((∑ i : Fin π.steps, dualPreFunc H (π.nodes i.castSucc)
    (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) * (π.dt i : ℝ)) +
    Φ (r.1.1 m (Fin.last π.steps)))

/-- Case 2 second loss function `\eqref{eq-loss-2}` (`|F_y|^2 + |F_z|^2`). -/
def case2Loss2 (θ_uv θ_yz : Case1ParamIdx n d → ℝ) : ℝ :=
  let r := case2Rollout π a act dB θ_uv θ_yz
  (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin π.steps,
    (‖dualPreFunc_gradY H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
        (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i)‖ ^ 2 +
     ‖dualPreFunc_gradZ H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
        (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i)‖ ^ 2)

/-- Alternative direct maximization objective `\eqref{eq-J-F}` (`L772-774`, `L1142-1143`). -/
def case2MaxObjective (θ_uv θ_yz : Case1ParamIdx n d → ℝ) : ℝ :=
  let r := case2Rollout π a act dB θ_uv θ_yz
  (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin π.steps, dualPreFunc H (π.nodes i.castSucc)
    (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) * (π.dt i : ℝ)

/-- Monte Carlo backward approximation `y_{t_i}^π` for Case 2 (`\eqref{eq:Y_F}`, Alg. 2). -/
def case2BackY (x : Fin M → Fin (π.steps + 1) → State n) (u : Fin M → Fin π.steps → State n)
    (v : Fin M → Fin π.steps → MatrixSpace n d) (y : Fin M → Fin π.steps → State n)
    (z : Fin M → Fin π.steps → MatrixSpace n d) (i : Fin (π.steps + 1)) : State n :=
  (1 / (M : ℝ)) • ∑ m : Fin M,
    ((∑ j ∈ Finset.univ.filter (fun j : Fin π.steps ↦ i.val ≤ j.val), (-(π.dt j : ℝ)) •
        dualPreFunc_gradX H (π.nodes j.castSucc)
          (x m j.castSucc) (u m j) (v m j) (y m j) (z m j)) -
      phiGrad Φ (x m (Fin.last π.steps)))

/-- Inner step `k` of Algorithm 2 (`L810-816`): updates `θ_uv` (`k = 0`) or `θ_yz` (`k ≥ 1`). -/
def alg2InnerStep (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) (k : ℕ) :
    Optimization.AdamState (Case1ParamIdx n d) × Optimization.AdamState (Case1ParamIdx n d) :=
  if k = 0 then (Optimization.adamStep cfg st.1
    (paramGradient (fun θ ↦ case2Loss1 π a H Φ act dB θ st.2.params) st.1.params), st.2)
  else (st.1, Optimization.adamStep cfg st.2
    (paramGradient (fun θ ↦ case2Loss2 π a H act dB st.1.params θ) st.2.params))

/-- One outer iteration `l` of Algorithm 2 (`k = 0 .. κ + 1`, `L797-818`). -/
def alg2Step (κ : ℕ) (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) :
    Optimization.AdamState (Case1ParamIdx n d) × Optimization.AdamState (Case1ParamIdx n d) :=
  Nat.rec (alg2InnerStep π a H Φ act dB cfg st 0)
    (fun k acc ↦ alg2InnerStep π a H Φ act dB cfg acc (k + 1)) (κ + 1)

/-- Multi-step outer loop of Algorithm 2 (`l = 0 .. maxstep`, i.e. `maxstep + 1` updates). -/
def alg2Loop (κ maxstep : ℕ) (st₀ : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) :
    Optimization.AdamState (Case1ParamIdx n d) × Optimization.AdamState (Case1ParamIdx n d) :=
  (alg2Step π a H Φ act dB cfg κ)^[maxstep + 1] st₀

@[simp] theorem alg2InnerStep_zero_snd (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) :
    (alg2InnerStep π a H Φ act dB cfg st 0).2 = st.2 := by dsimp [alg2InnerStep]
@[simp] theorem alg2InnerStep_succ_fst (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) (k : ℕ) :
    (alg2InnerStep π a H Φ act dB cfg st (k + 1)).1 = st.1 := by simp [alg2InnerStep]

theorem alg2Step_fst (κ : ℕ) (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) :
    (alg2Step π a H Φ act dB cfg κ st).1 = (alg2InnerStep π a H Φ act dB cfg st 0).1 := by
  induction κ with
  | zero => exact alg2InnerStep_succ_fst π a H Φ act dB cfg _ 0
  | succ κ ih =>
    change (alg2InnerStep π a H Φ act dB cfg (alg2Step π a H Φ act dB cfg κ st) (κ + 2)).1 = _
    rw [alg2InnerStep_succ_fst, ih]

theorem alg2InnerStep_uv_params_of_zero (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) (i : Case1ParamIdx n d)
    (hm : st.1.firstMoment i = 0)
    (hg : paramGradient (fun θ ↦ case2Loss1 π a H Φ act dB θ st.2.params) st.1.params i = 0) :
    (alg2InnerStep π a H Φ act dB cfg st 0).1.params i = st.1.params i :=
  Optimization.adamStep_params_of_zero cfg st.1 _ i hm hg

theorem alg2InnerStep_yz_params_of_zero (st : Optimization.AdamState (Case1ParamIdx n d) ×
      Optimization.AdamState (Case1ParamIdx n d)) (k : ℕ) (i : Case1ParamIdx n d)
    (hm : st.2.firstMoment i = 0)
    (hg : paramGradient (fun θ ↦ case2Loss2 π a H act dB st.1.params θ) st.2.params i = 0) :
    (alg2InnerStep π a H Φ act dB cfg st (k + 1)).2.params i = st.2.params i := by
  simp only [alg2InnerStep, Nat.succ_ne_zero, ↓reduceIte]
  exact Optimization.adamStep_params_of_zero cfg st.2 _ i hm hg
end Case2

theorem case2Loss2_nonneg {T : ℝ≥0} {n d M : ℕ} (π : TimePartition T) (a : State n)
    (H : ℝ≥0 → PhaseSpace n d → ℝ) (act : ℝ → ℝ)
    (dB : Fin M → Fin π.steps → Fin d → ℝ) (θ_uv θ_yz : Case1ParamIdx n d → ℝ) :
    0 ≤ case2Loss2 π a H act dB θ_uv θ_yz := by
  unfold case2Loss2; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma dualPreFunc_eq_inner_sub_toLp {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (t : ℝ≥0) (x u : State n) (v : MatrixSpace n d) (yz : DualSpace n d) :
    dualPreFunc H t x u v (dualY yz) (dualZ yz) =
      ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) := by
  rw [dualPreFunc_apply, ← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual, mkPhase_def]

private lemma dual_fiber_diff_of_luc {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x y : State n} {z : MatrixSpace n d}
    (hluc : Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    DifferentiableAt ℝ (fun y' ↦ H t (mkPhase x y' z)) y ∧
      DifferentiableAt ℝ (fun z' ↦ H t (mkPhase x y z')) z ∧
      DifferentiableAt ℝ (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) (mkDual y z) := by
  have hd : Differentiable ℝ (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) :=
    hluc.contDiff.differentiable (by norm_num)
  have h1 : (fun y' : State n ↦ H t (mkPhase x y' z)) =
      (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) ∘
        (fun y' : State n ↦ dualInlCLM n d y' + mkDual 0 z) := by
    ext y'; simp [mkPhase_def, dualInlCLM_apply, ← mkDual_add]
  have h2 : (fun z' : MatrixSpace n d ↦ H t (mkPhase x y z')) =
      (fun yz' : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz'))) ∘
        (fun z' : MatrixSpace n d ↦ mkDual y 0 + dualInrCLM n d z') := by
    ext z'; simp [mkPhase_def, dualInrCLM_apply, ← mkDual_add]
  exact ⟨h1 ▸ (hd _).comp y ((dualInlCLM n d).differentiableAt.add_const _),
    h2 ▸ (hd _).comp z ((dualInrCLM n d).differentiableAt.const_add _), hd _⟩

private lemma dualPreFunc_grad_zero_iff_isMaxOn {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hluc : Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    (dualPreFunc_gradY H t x u v y z = 0 ∧ dualPreFunc_gradZ H t x u v y z = 0) ↔
      IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H t x u v (dualY yz) (dualZ yz)) Set.univ
        (mkDual y z) := by
  obtain ⟨hdy, hdz, hdyz⟩ := dual_fiber_diff_of_luc hluc
  rw [dualPreFunc_gradY_eq hdy, dualPreFunc_gradZ_eq hdz, sub_eq_zero, sub_eq_zero]
  simp_rw [dualPreFunc_eq_inner_sub_toLp]
  rw [Convex.isMaxOn_inner_sub_iff_gradient_eq hluc, ← hamGradYZ_apply, hamGradYZ_mkDual hdyz,
    dual_eq_iff, dualY_mkDual, dualZ_mkDual, dualY_mkDual, dualZ_mkDual,
    eq_comm (a := u), eq_comm (a := v)]

private lemma isMaxOn_dualPreFunc_iff_legendreCost {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    {t : ℝ≥0} {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hluc : Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hsup : Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H t x u v (dualY yz) (dualZ yz)) Set.univ
        (mkDual y z) ↔ dualPreFunc H t x u v y z = legendreCost H t x u v := by
  simp_rw [dualPreFunc_eq_inner_sub_toLp]
  rw [legendreCost_apply, Convex.parametricFenchel_apply,
    ← Convex.inner_sub_eq_fenchelDual_iff_isMaxOn hluc hsup,
    ← dualPreFunc_eq_inner_sub_toLp H t x u v (mkDual y z), dualY_mkDual, dualZ_mkDual]

private lemma dualPreFunc_le_legendreCost {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x u : State n} {v : MatrixSpace n d} {y : State n} {z : MatrixSpace n d}
    (hluc : Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))))
    (hsup : Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz)))) :
    dualPreFunc H t x u v y z ≤ legendreCost H t x u v := by
  have hle := Dynamics.inner_le_add_fenchelDual hluc hsup (mkDual y z) (mkDual u v)
  have hval := dualPreFunc_eq_inner_sub_toLp H t x u v (mkDual y z)
  rw [legendreCost_apply, Convex.parametricFenchel_apply]; rw [dualY_mkDual, dualZ_mkDual] at hval
  linarith

/-- Equivalence of `case2Loss2 = 0` (`0 < M`) with pointwise `(F_y, F_z) = 0`, global
maximization of `dualPreFunc`, and attainment of `legendreCost H`. -/
theorem case2Loss2_eq_zero_iff {T : ℝ≥0} {n d M : ℕ} (hM : 0 < M) (π : TimePartition T)
    (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (act : ℝ → ℝ)
    (dB : Fin M → Fin π.steps → Fin d → ℝ) (θ_uv θ_yz : Case1ParamIdx n d → ℝ)
    (hfib : ∀ (m : Fin M) (i : Fin π.steps),
      let r := case2Rollout π a act dB θ_uv θ_yz
      let x₀ := r.1.1 m i.castSucc
      Dynamics.IsLocallyUniformlyConvex
        (fun yz : DualSpace n d ↦ H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz))) ∧
      Dynamics.IsSuperlinear
        (fun yz : DualSpace n d ↦ H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz)))) :
    let r := case2Rollout π a act dB θ_uv θ_yz
    (case2Loss2 π a H act dB θ_uv θ_yz = 0 ↔ ∀ (m : Fin M) (i : Fin π.steps),
      dualPreFunc_gradY H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
          (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0 ∧
        dualPreFunc_gradZ H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
          (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0) ∧
    (case2Loss2 π a H act dB θ_uv θ_yz = 0 ↔ ∀ (m : Fin M) (i : Fin π.steps),
      IsMaxOn (fun yz : DualSpace n d ↦ dualPreFunc H (π.nodes i.castSucc)
        (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i) (dualY yz) (dualZ yz)) Set.univ
        (mkDual (r.2.1 m i) (r.2.2 m i))) ∧
    (case2Loss2 π a H act dB θ_uv θ_yz = 0 ↔ ∀ (m : Fin M) (i : Fin π.steps),
      dualPreFunc H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i)
        (r.2.1 m i) (r.2.2 m i) = legendreCost H (π.nodes i.castSucc)
        (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i)) := by
  intro r
  have hMpos : (0 : ℝ) < (1 / (M : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have h1 : case2Loss2 π a H act dB θ_uv θ_yz = 0 ↔ ∀ (m : Fin M) (i : Fin π.steps),
      dualPreFunc_gradY H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
          (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0 ∧
        dualPreFunc_gradZ H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i)
          (r.1.2.2 m i) (r.2.1 m i) (r.2.2 m i) = 0 := by
    change (1 / (M : ℝ)) * _ = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hMpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Finset.mem_univ, forall_true_left]
    refine ⟨fun h m i ↦ ?_,
      fun h m ↦ Finset.sum_eq_zero fun j _ ↦ by rw [(h m j).1, (h m j).2]; simp⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp (h m) i (mem_univ _)
    exact ⟨norm_eq_zero.mp (by nlinarith), norm_eq_zero.mp (by nlinarith)⟩
  exact ⟨h1, h1.trans (forall₂_congr fun m i ↦ dualPreFunc_grad_zero_iff_isMaxOn (hfib m i).1),
    h1.trans (forall₂_congr fun m i ↦ (dualPreFunc_grad_zero_iff_isMaxOn (hfib m i).1).trans
      (isMaxOn_dualPreFunc_iff_legendreCost (hfib m i).1 (hfib m i).2))⟩

/-- Weak duality and exact optimality gap (`0 < M`): `case2Loss1 ≤ discreteCost (legendreCost H)`
with equality iff `case2Loss2 = 0`. -/
theorem case2Loss1_le_discreteCost_and_eq_iff {T : ℝ≥0} {n d M : ℕ} (hM : 0 < M)
    (π : TimePartition T) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (act : ℝ → ℝ) (dB : Fin M → Fin π.steps → Fin d → ℝ) (θ_uv θ_yz : Case1ParamIdx n d → ℝ)
    (hfib : ∀ (m : Fin M) (i : Fin π.steps),
      let r := case2Rollout π a act dB θ_uv θ_yz
      let x₀ := r.1.1 m i.castSucc
      Dynamics.IsLocallyUniformlyConvex
        (fun yz : DualSpace n d ↦ H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz))) ∧
      Dynamics.IsSuperlinear
        (fun yz : DualSpace n d ↦ H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz)))) :
    let r := case2Rollout π a act dB θ_uv θ_yz
    case2Loss1 π a H Φ act dB θ_uv θ_yz ≤
      discreteCost π (legendreCost H) Φ r.1.1 r.1.2.1 r.1.2.2 ∧
    (case2Loss1 π a H Φ act dB θ_uv θ_yz =
      discreteCost π (legendreCost H) Φ r.1.1 r.1.2.1 r.1.2.2 ↔
      case2Loss2 π a H act dB θ_uv θ_yz = 0) := by
  intro r; have hMpos : (0 : ℝ) < (1 / (M : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hpt_le (m : Fin M) (i : Fin π.steps) :=
    dualPreFunc_le_legendreCost (u := r.1.2.1 m i) (v := r.1.2.2 m i) (y := r.2.1 m i)
      (z := r.2.2 m i) (hfib m i).1 (hfib m i).2
  refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ add_le_add
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hpt_le m i) (π.dt i).coe_nonneg)
    le_rfl) hMpos.le, ?_⟩
  rw [(case2Loss2_eq_zero_iff hM π a H act dB θ_uv θ_yz hfib).2.2]
  have hdiff : discreteCost π (legendreCost H) Φ r.1.1 r.1.2.1 r.1.2.2 -
      case2Loss1 π a H Φ act dB θ_uv θ_yz =
      (1 / (M : ℝ)) * ∑ m : Fin M, ∑ i : Fin π.steps,
        (legendreCost H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i) -
          dualPreFunc H (π.nodes i.castSucc) (r.1.1 m i.castSucc) (r.1.2.1 m i) (r.1.2.2 m i)
            (r.2.1 m i) (r.2.2 m i)) * (π.dt i : ℝ) := by
    unfold discreteCost case2Loss1; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
  rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hMpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hpt_le _ i)) (π.dt i).coe_nonneg)]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h m i ↦ ?_, fun h m ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h m j, sub_self, zero_mul]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (sub_nonneg.mpr (hpt_le m j)) (π.dt j).coe_nonneg)).mp (h m) i (mem_univ _)
  rw [mul_eq_zero, or_iff_left (NNReal.coe_pos.mpr (π.dt_pos i)).ne', sub_eq_zero] at hi
  exact hi.symm

/-! ### 6. Joint Non-Vacuity Witness (`exists_nontrivial_algorithm_witness`) -/

private lemma diff_paramProj {ι : Type*} (i : ι) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) :=
  ContinuousLinearMap.differentiable
    ({ toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ) } :
      EuclideanSpace ℝ ι →L[ℝ] ℝ)

private lemma differentiable_elu_one : Differentiable ℝ (Real.elu 1) := by
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (((Real.hasDerivAt_exp x).sub_const 1).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Iio_mem_nhds hx) fun t ht ↦ (Real.elu_of_neg ht).trans (one_mul _))).differentiableAt
  · have hL : Filter.Tendsto (slope (Real.elu 1) 0) (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
      refine ((by simpa using (Real.hasDerivAt_exp 0).sub_const 1 :
        HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) 1 0).tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); simp [slope, Real.elu_of_neg ht]
    have hR : Filter.Tendsto (slope (Real.elu 1) 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      refine ((hasDerivAt_id (0 : ℝ)).tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [slope, Real.elu_of_nonneg ht.le]
    exact (hasDerivAt_iff_tendsto_slope.mpr
      (by rw [← Set.Iio_union_Ioi, nhdsWithin_union]; exact hL.sup hR)).differentiableAt
  · exact ((hasDerivAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx)
      fun t ht ↦ Real.elu_of_nonneg ht.le)).differentiableAt

private lemma differentiable_annChainOfParams_realize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ → ℝ} (ha : Differentiable ℝ a) :
    ∀ {m : ℕ} (dims : Fin (m + 2) → ℕ) (θ : E → ArchParamIdx (m + 1) dims → ℝ)
      (_hθ : ∀ idx, Differentiable ℝ (fun e ↦ θ e idx)) (x : E → Fin (dims 0) → ℝ)
      (_hx : ∀ j, Differentiable ℝ (fun e ↦ x e j)) (i : Fin (dims (Fin.last (m + 1)))),
      Differentiable ℝ (fun e ↦ (annChainOfParams dims (θ e)).realize a (x e) i)
  | 0, _, θ, hθ, x, hx, i => by
    simp only [annChainOfParams, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact (Differentiable.fun_sum fun j _ ↦ (hθ _).mul (hx j)).add (hθ _)
  | _ + 1, dims, θ, hθ, x, hx, i =>
    differentiable_annChainOfParams_realize ha (fun k ↦ dims k.succ)
      (fun e ⟨k, p⟩ ↦ θ e ⟨k.succ, p⟩) (fun _ ↦ hθ _)
      (fun e j ↦ a ((∑ l : Fin (dims 0), θ e ⟨0, Sum.inl (j, l)⟩ * x e l) + θ e ⟨0, Sum.inr j⟩))
      (fun _ ↦ ha.comp ((Differentiable.fun_sum fun l _ ↦ (hθ _).mul (hx l)).add (hθ _))) i

private lemma differentiable_annOfParams_realizeAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ → ℝ} (ha : Differentiable ℝ a) {m inD outD : ℕ}
    (dims : Fin (m + 2) → ℕ) (hin : dims 0 = inD) (hout : dims (Fin.last (m + 1)) = outD)
    (θ : E → ArchParamIdx (m + 1) dims → ℝ) (hθ : ∀ idx, Differentiable ℝ (fun e ↦ θ e idx))
    (x : E → Fin inD → ℝ) (hx : ∀ j, Differentiable ℝ (fun e ↦ x e j)) (i : Fin outD) :
    Differentiable ℝ (fun e ↦ (annOfParams dims (θ e)).realizeAt a hin hout (x e) i) := by
  subst hin; subst hout
  dsimp only [NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.castVec_rfl,
    annOfParams, NeuralNetwork.ANN.realize_mk]
  exact differentiable_annChainOfParams_realize ha dims θ hθ x hx i

private lemma paramGradient_ne_zero_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : (ι → ℝ) → ℝ} {θ : ι → ℝ}
    (hdiff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ))
    (idx : ι) {D : ℝ} (hD : D ≠ 0)
    (hderiv : HasDerivAt (fun r : ℝ ↦ L (Function.update θ idx r)) D (θ idx)) :
    paramGradient L θ idx ≠ 0 := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single idx (1 : ℝ))
  let γ : ℝ → EuclideanSpace ℝ ι := fun r ↦ WithLp.toLp 2 (Function.update θ idx r)
  have hγ_eq : γ = fun r ↦ (WithLp.toLp 2 (Function.update θ idx 0)) + r • e := by
    ext r j; simp only [γ, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hj : j = idx <;> simp [hj]
  have h0 : γ (θ idx) = WithLp.toLp 2 θ := by ext j; simp [γ]
  have hγ_deriv : HasDerivAt γ e (θ idx) := by
    rw [hγ_eq]
    simpa using ((hasDerivAt_id (θ idx)).smul_const e).const_add
      (WithLp.toLp 2 (Function.update θ idx 0))
  have hcomp : HasDerivAt (fun r : ℝ ↦ L (Function.update θ idx r))
      ⟪gradient (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ), e⟫_ℝ (θ idx) := by
    have hg := ((h0 ▸ hdiff).hasGradientAt.hasFDerivAt.comp_hasDerivAt (θ idx) hγ_deriv).congr_deriv
      (by rw [InnerProductSpace.toDual_apply_apply])
    rwa [h0] at hg
  have heq : ⟪gradient (fun p : EuclideanSpace ℝ ι ↦ L p.ofLp) (WithLp.toLp 2 θ), e⟫_ℝ =
      paramGradient L θ idx := by
    rw [PiLp.inner_apply, Finset.sum_eq_single idx (fun j _ hj ↦ by simp [e, hj])
      (fun h ↦ absurd (Finset.mem_univ idx) h)]; simp [e, paramGradient]
  rw [← heq, hcomp.unique hderiv]; exact hD

private lemma adamStep_init_params_ne {ι : Type*} (θ g : ι → ℝ) (idx : ι) (hg : g idx ≠ 0) :
    (Optimization.adamStep Optimization.adamDefaultParams
      (Optimization.AdamState.init θ) g).params idx ≠ θ idx := by
  rw [Optimization.adamStep_init_params _ _ _ _ (by norm_num) (by norm_num)]
  have hden : |g idx| + Optimization.adamDefaultParams.eps ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg _) (by norm_num))
  intro h
  rcases mul_eq_zero.mp (by linarith : Optimization.adamDefaultParams.lr *
      (g idx / (|g idx| + Optimization.adamDefaultParams.eps)) = 0) with hlr | hdiv
  · norm_num at hlr
  · exact hg ((div_eq_zero_iff.mp hdiv).resolve_right hden)

private def witnessBiasParam (outD : ℕ) (c : ℝ) :
    ArchParamIdx 4 (paperArchDims (1 + 1) outD (1 + 10)) → ℝ
  | ⟨k, p⟩ => match k.val, p with | 3, Sum.inr _ => c | _, _ => 0

private lemma eval_witnessBiasParam {outD : ℕ} (hout : outD = 1) (c : ℝ) (t : ℝ≥0)
    (x : State 1)
    (hin' : (annOfParams (paperArchDims (1 + 1) outD (1 + 10))
      (witnessBiasParam outD c)).inDim = 1 + 1)
    (hout' : (annOfParams (paperArchDims (1 + 1) outD (1 + 10))
      (witnessBiasParam outD c)).outDim = outD) :
    (annOfParams (paperArchDims (1 + 1) outD (1 + 10)) (witnessBiasParam outD c)).realizeAt
      (Real.elu 1) hin' hout' (stateTimeInput t x) = fun _ ↦ c := by
  subst hout; ext i; fin_cases i
  rw [NeuralNetwork.ANN.realizeAt_apply]
  dsimp only [annOfParams]
  rw [NeuralNetwork.ANN.realize_mk]
  dsimp only [annChainOfParams]
  simp only [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_def,
    Matrix.mulVec, dotProduct, Matrix.of_apply, witnessBiasParam,
    Fin.val_zero, Fin.val_succ, zero_mul, Finset.sum_const_zero, zero_add, Real.elu_zero]

private lemma eval_case1CtrlU_witness {T : ℝ≥0} (π : TimePartition T) (c : ℝ)
    (f : ArchParamIdx 4 (paperArchDims (1 + 1) (1 * 1) (1 + 10)) → ℝ)
    (i : Fin π.steps) (x : State 1) :
    case1CtrlU π (Real.elu 1) (Sum.elim (witnessBiasParam 1 c) f) i x =
      WithLp.toLp 2 fun _ ↦ c := by
  dsimp only [case1CtrlU, evalStateNet, case1NetU]
  rw [show (Sum.elim (witnessBiasParam 1 c) f) ∘ Sum.inl = witnessBiasParam 1 c from rfl]
  exact congrArg (WithLp.toLp 2) (eval_witnessBiasParam rfl c _ _ rfl rfl)

private lemma eval_case1CtrlV_witness {T : ℝ≥0} (π : TimePartition T) (c : ℝ)
    (f : ArchParamIdx 4 (paperArchDims (1 + 1) 1 (1 + 10)) → ℝ)
    (i : Fin π.steps) (x : State 1) :
    case1CtrlV π (Real.elu 1) (Sum.elim f (witnessBiasParam (1 * 1) c)) i x =
      WithLp.toLp 2 fun _ ↦ c := by
  dsimp only [case1CtrlV, evalMatrixNet, case1NetV]
  rw [show (Sum.elim f (witnessBiasParam (1 * 1) c)) ∘ Sum.inr =
    witnessBiasParam (1 * 1) c from rfl]
  ext ⟨j, k⟩; fin_cases j; fin_cases k
  exact congrFun (eval_witnessBiasParam (outD := 1 * 1) rfl c _ _ rfl rfl) _

private lemma diff_case1CtrlU {T : ℝ≥0} {n d : ℕ} (π : TimePartition T) (k : Fin π.steps)
    {X : EuclideanSpace ℝ (Case1ParamIdx n d) → State n}
    (hX : ∀ j, Differentiable ℝ (fun p ↦ (X p).ofLp j)) (i : Fin n) :
    Differentiable ℝ (fun p ↦ (case1CtrlU π (Real.elu 1) p.ofLp k (X p)).ofLp i) :=
  differentiable_annOfParams_realizeAt (EuclideanSpace ℝ (Case1ParamIdx n d))
    differentiable_elu_one (paperArchDims (n + 1) n (n + 10)) rfl rfl
    (fun p q ↦ p.ofLp (Sum.inl q)) (fun q ↦ diff_paramProj (ι := Case1ParamIdx n d) (Sum.inl q))
    (fun p ↦ stateTimeInput (π.nodes k.castSucc) (X p))
    (Fin.cases (by simp only [stateTimeInput_zero]; exact differentiable_const _)
      (fun j ↦ by simp only [stateTimeInput_succ]; exact hX j)) i

private lemma diff_case1CtrlV {T : ℝ≥0} {n d : ℕ} (π : TimePartition T) (k : Fin π.steps)
    {X : EuclideanSpace ℝ (Case1ParamIdx n d) → State n}
    (hX : ∀ j, Differentiable ℝ (fun p ↦ (X p).ofLp j)) (i : Fin n) (j : Fin d) :
    Differentiable ℝ (fun p ↦ (case1CtrlV π (Real.elu 1) p.ofLp k (X p)).ofLp (i, j)) :=
  differentiable_annOfParams_realizeAt (EuclideanSpace ℝ (Case1ParamIdx n d))
    differentiable_elu_one (paperArchDims (n + 1) (n * d) (n + 10)) rfl rfl
    (fun p q ↦ p.ofLp (Sum.inr q)) (fun q ↦ diff_paramProj (ι := Case1ParamIdx n d) (Sum.inr q))
    (fun p ↦ stateTimeInput (π.nodes k.castSucc) (X p))
    (Fin.cases (by simp only [stateTimeInput_zero]; exact differentiable_const _)
      (fun l ↦ by simp only [stateTimeInput_succ]; exact hX l)) (finProdFinEquiv (i, j))

private lemma diff_case1State {T : ℝ≥0} {n d : ℕ} (π : TimePartition T) (a : State n)
    (dB₀ : Fin π.steps → Fin d → ℝ) (k : ℕ) (i : Fin n) :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx n d) ↦
      (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
        (case1CtrlV π (Real.elu 1) p.ofLp) dB₀ k).ofLp i) := by
  induction k generalizing i with
  | zero => simp only [eulerMaruyamaState]; exact differentiable_const _
  | succ k ih =>
    let X (p : EuclideanSpace ℝ (Case1ParamIdx n d)) := eulerMaruyamaState π a
      (case1CtrlU π (Real.elu 1) p.ofLp) (case1CtrlV π (Real.elu 1) p.ofLp) dB₀ k
    by_cases hk : k < π.steps
    · have hU := diff_case1CtrlU π ⟨k, hk⟩ ih i
      have hV (j : Fin d) := diff_case1CtrlV π ⟨k, hk⟩ ih i j
      have hstep : (fun p ↦ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
          (case1CtrlV π (Real.elu 1) p.ofLp) dB₀ (k + 1)).ofLp i) = fun p ↦ (X p).ofLp i +
          (π.dt ⟨k, hk⟩ : ℝ) * (case1CtrlU π (Real.elu 1) p.ofLp ⟨k, hk⟩ (X p)).ofLp i +
          ∑ j : Fin d, (case1CtrlV π (Real.elu 1) p.ofLp ⟨k, hk⟩ (X p)).ofLp (i, j) *
            dB₀ ⟨k, hk⟩ j := by ext p; simp [X, eulerMaruyamaState, hk, applyDiff_ofLp]
      rw [hstep]
      exact ((ih i).add (hU.const_mul _)).add (Differentiable.fun_sum fun j _ ↦ (hV j).mul_const _)
    · have hstep : (fun p ↦ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
          (case1CtrlV π (Real.elu 1) p.ofLp) dB₀ (k + 1)).ofLp i) = fun p ↦ (X p).ofLp i := by
        ext p; simp [X, eulerMaruyamaState, hk]
      rw [hstep]; exact ih i

/-- Joint non-vacuity witness instantiating `uniformPartition`, `IsPaperArchNet`, `Real.elu 1`,
`Optimization.adamDefaultParams`, `ex1H`, `ex1Phi 1`, `case1Rollout`, `alg1Step`, `alg2Step`, and
verifying `case2Loss2 = 0`, `case2Loss1 = discreteCost`, exact `θ_yz` stationarity, and nontrivial
parameter updates on `θ_uv`. -/
theorem exists_nontrivial_algorithm_witness :
    let π := uniformPartition (T := (1 : ℝ≥0)) one_pos 2 (by norm_num)
    let a : State 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let dB : Fin 1 → Fin π.steps → Fin 1 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
    ∃ θ_uv θ_yz : Case1ParamIdx 1 1 → ℝ,
      IsPaperArchNet 1 1 (case1NetU θ_uv) ∧ IsPaperArchNet 1 (1 * 1) (case1NetV θ_uv) ∧
      IsPaperArchNet 1 1 (case1NetU θ_yz) ∧ IsPaperArchNet 1 (1 * 1) (case1NetV θ_yz) ∧
      let r := case1Rollout π a (Real.elu 1) dB θ_uv
      case2Loss2 π a ex1H (Real.elu 1) dB θ_uv θ_yz = 0 ∧
      case2Loss1 π a ex1H (ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Real.elu 1) dB θ_uv θ_yz =
        discreteCost π (legendreCost ex1H) (ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ))
          r.1 r.2.1 r.2.2 ∧
      (alg1Step π a (legendreCost ex1H) (ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Real.elu 1) dB
        Optimization.adamDefaultParams (Optimization.AdamState.init θ_uv)).params ≠ θ_uv ∧
      (alg2Step π a ex1H (ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Real.elu 1) dB
        Optimization.adamDefaultParams 0
        (Optimization.AdamState.init θ_uv, Optimization.AdamState.init θ_yz)).1.params ≠ θ_uv ∧
      (alg2InnerStep π a ex1H (ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Real.elu 1) dB
        Optimization.adamDefaultParams
        (Optimization.AdamState.init θ_uv, Optimization.AdamState.init θ_yz) 1).2.params =
        θ_yz := by
  intro π a dB
  let i0 : Fin π.steps := ⟨0, by simp [π]⟩; let i1 : Fin π.steps := ⟨1, by simp [π]⟩
  let θ_r : ℝ → Case1ParamIdx 1 1 → ℝ :=
    fun r ↦ Sum.elim (witnessBiasParam 1 2) (witnessBiasParam (1 * 1) r)
  let θ_uv := θ_r (-2)
  let θ_yz : Case1ParamIdx 1 1 → ℝ :=
    Sum.elim (witnessBiasParam 1 2) (witnessBiasParam (1 * 1) (-1))
  let Φ := ex1Phi (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine ⟨θ_uv, θ_yz, annOfParams_isPaperArchNet _ _ _, annOfParams_isPaperArchNet _ _ _,
    annOfParams_isPaperArchNet _ _ _, annOfParams_isPaperArchNet _ _ _, ?_⟩
  have hdt (i : Fin π.steps) : (π.dt i : ℝ) = 1 / 2 := by
    have h : π.dt i = (1 : ℝ≥0) / (2 : ℕ) :=
      uniformPartition_dt (T := (1 : ℝ≥0)) one_pos 2 (by norm_num) ⟨i.val, i.isLt⟩
    rw [h]; norm_num
  have hsum2 (g : Fin π.steps → ℝ) : ∑ i : Fin π.steps, g i = g i0 + g i1 := by
    have heq : (Finset.univ : Finset (Fin π.steps)) = {i0, i1} := by
      ext j; fin_cases j <;> simp [i0, i1]
    rw [heq, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)]
  have hlast : Fin.last π.steps = i1.succ := Fin.ext (by simp [i1, π])
  have hU_r (r : ℝ) (i : Fin π.steps) (x : State 1) :
      case1CtrlU π (Real.elu 1) (θ_r r) i x = WithLp.toLp 2 fun _ ↦ 2 :=
    eval_case1CtrlU_witness π 2 _ i x
  have hV_r (r : ℝ) (i : Fin π.steps) (x : State 1) :
      case1CtrlV π (Real.elu 1) (θ_r r) i x = WithLp.toLp 2 fun _ ↦ r :=
    eval_case1CtrlV_witness π r _ i x
  have hY_c (i : Fin π.steps) (x : State 1) :
      case1CtrlU π (Real.elu 1) θ_yz i x = WithLp.toLp 2 fun _ ↦ 2 :=
    eval_case1CtrlU_witness π 2 _ i x
  have hZ_c (i : Fin π.steps) (x : State 1) :
      case1CtrlV π (Real.elu 1) θ_yz i x = WithLp.toLp 2 fun _ ↦ -1 :=
    eval_case1CtrlV_witness π (-1) _ i x
  let em (r : ℝ) := eulerMaruyamaNode π a (case1CtrlU π (Real.elu 1) (θ_r r))
    (case1CtrlV π (Real.elu 1) (θ_r r)) (dB 0)
  have hX0 (r : ℝ) : em r i0.castSucc = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
    dsimp only [em]; rw [show i0.castSucc = 0 from rfl, eulerMaruyamaNode_zero]
  have hX1 (r : ℝ) : em r i1.castSucc = WithLp.toLp 2 fun _ ↦ (2 : ℝ) + (1 / 2 : ℝ) * r := by
    dsimp only [em]; rw [show i1.castSucc = i0.succ from rfl, eulerMaruyamaNode_succ]
    dsimp only; have h0 := hX0 r; dsimp only [em] at h0; rw [h0, hU_r, hV_r, hdt]
    ext j; fin_cases j; simp [applyDiff_ofLp, dB]; ring
  have hX2 (r : ℝ) : em r (Fin.last π.steps) = WithLp.toLp 2 fun _ ↦ (3 : ℝ) + r := by
    dsimp only [em]; rw [hlast, eulerMaruyamaNode_succ]
    dsimp only; have h1 := hX1 r; dsimp only [em] at h1; rw [h1, hU_r, hV_r, hdt]
    ext j; fin_cases j; simp [applyDiff_ofLp, dB]; ring
  have hfib : ∀ (m : Fin 1) (i : Fin π.steps),
      let r := case2Rollout π a (Real.elu 1) dB θ_uv θ_yz
      let x₀ := r.1.1 m i.castSucc
      Dynamics.IsLocallyUniformlyConvex
        (fun yz : DualSpace 1 1 ↦ ex1H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz))) ∧
      Dynamics.IsSuperlinear
        (fun yz : DualSpace 1 1 ↦ ex1H (π.nodes i.castSucc) (WithLp.toLp 2 (x₀, yz))) :=
    fun _ _ ↦ isLocallyUniformlyConvex_and_isSuperlinear_ex1H _ _
  have hL2 : case2Loss2 π a ex1H (Real.elu 1) dB θ_uv θ_yz = 0 := by
    rw [(case2Loss2_eq_zero_iff one_pos π a ex1H (Real.elu 1) dB θ_uv θ_yz hfib).1]
    intro m i; rcases Fin.eq_zero m with rfl
    let r2 := case2Rollout π a (Real.elu 1) dB θ_uv θ_yz
    have hd := dual_fiber_diff_of_luc (y := r2.2.1 0 i) (z := r2.2.2 0 i) (hfib 0 i).1
    rw [dualPreFunc_gradY_eq hd.1, dualPreFunc_gradZ_eq hd.2.1, hamGradY_ex1H, hamGradZ_ex1H]
    have hx_eq : ∀ j : Fin π.steps, r2.1.1 0 j.castSucc = WithLp.toLp 2 fun _ ↦ (1 : ℝ) :=
      fun j ↦ by
        dsimp only [r2, case2Rollout, case1Rollout]; fin_cases j
        · exact hX0 (-2)
        · exact (hX1 (-2)).trans (by ext; simp; norm_num)
    change (case1CtrlU π (Real.elu 1) θ_uv i (r2.1.1 0 i.castSucc) -
        (r2.1.1 0 i.castSucc + (1 / 2 : ℝ) • case1CtrlU π (Real.elu 1) θ_yz i
          (r2.1.1 0 i.castSucc))) = 0 ∧
      (case1CtrlV π (Real.elu 1) θ_uv i (r2.1.1 0 i.castSucc) -
        (2 : ℝ) • case1CtrlV π (Real.elu 1) θ_yz i (r2.1.1 0 i.castSucc)) = 0
    rw [hx_eq i, hU_r, hV_r, hY_c, hZ_c]
    constructor
    · ext j; simp; norm_num
    · ext ⟨_, _⟩; simp
  have hL1_eq := (case2Loss1_le_discreteCost_and_eq_iff one_pos π a ex1H Φ (Real.elu 1) dB
    θ_uv θ_yz hfib).2.mpr hL2
  have hyz_stat : (alg2InnerStep π a ex1H Φ (Real.elu 1) dB Optimization.adamDefaultParams
      (Optimization.AdamState.init θ_uv, Optimization.AdamState.init θ_yz) 1).2.params = θ_yz := by
    ext p; refine alg2InnerStep_yz_params_of_zero π a ex1H Φ (Real.elu 1) dB
      Optimization.adamDefaultParams _ 0 p rfl ?_
    have hmin : IsMinOn (fun θ ↦ case2Loss2 π a ex1H (Real.elu 1) dB θ_uv θ) Set.univ θ_yz :=
      fun θ _ ↦ hL2.le.trans (case2Loss2_nonneg π a ex1H (Real.elu 1) dB θ_uv θ)
    simp only [Optimization.AdamState.init_params]; rw [paramGradient_eq_zero_of_isMinOn hmin]; rfl
  let idx : Case1ParamIdx 1 1 := Sum.inr ⟨Fin.last 3, Sum.inr ⟨0, by simp [paperArchDims]⟩⟩
  have hupd (r : ℝ) : Function.update θ_uv idx r = θ_r r := by
    ext p; rw [Function.update_apply]
    rcases p with p | ⟨k, q⟩
    · simp [idx, θ_uv, θ_r]
    · rcases q with p | ⟨i, hi⟩
      · have hne : (Sum.inr ⟨k, Sum.inl p⟩ : Case1ParamIdx 1 1) ≠ idx := by
          intro h; cases Sum.inr.inj h
        simp [hne, θ_uv, θ_r, witnessBiasParam]
      · by_cases hk3 : k.val = 3
        · have hk : k = Fin.last 3 := Fin.ext hk3
          subst hk
          have hi0 : i = 0 := by simp [paperArchDims] at hi; omega
          subst hi0
          have heq : (Sum.inr ⟨Fin.last 3, Sum.inr ⟨0, hi⟩⟩ : Case1ParamIdx 1 1) = idx := rfl
          rw [ite_eq_left heq]; simp [θ_r, witnessBiasParam]
        · have hne : (Sum.inr ⟨k, Sum.inr ⟨i, hi⟩⟩ : Case1ParamIdx 1 1) ≠ idx := by
            intro h; have h1 := congrArg Sigma.fst (Sum.inr.inj h)
            exact hk3 (by simpa using congrArg Fin.val h1)
          rw [ite_eq_right hne]; simp [θ_uv, θ_r, witnessBiasParam, hk3]
  have hX := diff_case1State π a (dB 0)
  have hdiffU (i : Fin π.steps) : Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
      (case1CtrlU π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
        (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) i.val)).ofLp 0) :=
    diff_case1CtrlU π i (hX i.val) 0
  have hdiffV (i : Fin π.steps) : Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
      (case1CtrlV π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
        (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) i.val)).ofLp (0, 0)) :=
    diff_case1CtrlV π i (hX i.val) 0 0
  have hdiff_ex1Phi : Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
      Φ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
        (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) π.steps)) := by
    have h1 : (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
        Φ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
          (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) π.steps)) =
        fun p ↦ (1 / 2 : ℝ) * (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
          (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) π.steps).ofLp 0 ^ 2 := by
      ext p; dsimp only [Φ]
      rw [ex1Phi_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq,
        EuclideanSpace.norm_sq_eq]
      simp [sq]
    rw [h1]; exact ((hX π.steps 0).pow 2).const_mul _
  have hdiff_c1 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
      case1Loss π a (legendreCost ex1H) Φ (Real.elu 1) dB p.ofLp) := by
    have hrew : (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
        case1Loss π a (legendreCost ex1H) Φ (Real.elu 1) dB p.ofLp) =
        fun p ↦ (1 / (1 : ℝ)) * ((∑ i : Fin π.steps,
          (((case1CtrlU π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a
              (case1CtrlU π (Real.elu 1) p.ofLp) (case1CtrlV π (Real.elu 1) p.ofLp)
              (dB 0) i.val)).ofLp 0 -
            (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
              (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) i.val).ofLp 0) ^ 2 +
          (1 / 4 : ℝ) * (case1CtrlV π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a
              (case1CtrlU π (Real.elu 1) p.ofLp) (case1CtrlV π (Real.elu 1) p.ofLp)
              (dB 0) i.val)).ofLp (0, 0) ^ 2) * (π.dt i : ℝ)) +
          Φ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
            (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) π.steps)) := by
      ext p; simp only [case1Loss, discreteCost, legendreCost_ex1H, Fin.sum_univ_one,
        case1Rollout, eulerMaruyamaNode, Fin.val_castSucc, Fin.val_last, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Nat.cast_one]
    rw [hrew]
    exact Differentiable.const_mul ((Differentiable.fun_sum fun i _ ↦
      ((((hdiffU i).sub (hX i.val 0)).pow 2).add
        (((hdiffV i).pow 2).const_mul _)).mul_const _).add hdiff_ex1Phi) _
  have hderiv_c1 : HasDerivAt (fun r : ℝ ↦ case1Loss π a (legendreCost ex1H) Φ (Real.elu 1) dB
      (Function.update θ_uv idx r)) (-1 / 2 : ℝ) (θ_uv idx) := by
    have heq : (fun r : ℝ ↦ case1Loss π a (legendreCost ex1H) Φ (Real.elu 1) dB
        (Function.update θ_uv idx r)) =
        fun r ↦ (1 / 2 : ℝ) + (3 / 8 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * (3 + r) ^ 2 := by
      ext r; rw [hupd r]
      simp only [case1Loss, discreteCost, legendreCost_ex1H, Φ, ex1Phi_apply, Fin.sum_univ_one,
        case1Rollout]
      change (1 / (1 : ℕ)) * (∑ i : Fin π.steps, (‖case1CtrlU π (Real.elu 1) (θ_r r) i
        (em r i.castSucc) - em r i.castSucc‖ ^ 2 + (1 / 4 : ℝ) * ‖case1CtrlV π (Real.elu 1)
        (θ_r r) i (em r i.castSucc)‖ ^ 2) * (π.dt i : ℝ) + (1 / 2 : ℝ) *
        ⟪WithLp.toLp 2 (1 *ᵥ (em r (Fin.last π.steps)).ofLp), em r (Fin.last π.steps)⟫_ℝ) = _
      rw [hsum2, hX0 r, hX1 r, hX2 r, hU_r, hV_r, hU_r, hV_r, hdt, hdt]
      simp [EuclideanSpace.norm_sq_eq, mul_pow]; ring
    have hθv : θ_uv idx = -2 := by simp [idx, θ_uv, θ_r, witnessBiasParam]
    rw [heq, hθv]
    convert ((hasDerivAt_const (-2 : ℝ) (1 / 2 : ℝ)).add
      ((hasDerivAt_pow 2 (-2 : ℝ)).const_mul (3 / 8 : ℝ))).add
      (((hasDerivAt_id (-2 : ℝ)).const_add 3).pow 2 |>.const_mul (1 / 2 : ℝ)) using 1
    all_goals first | rfl | norm_num
  have hdiff_c2 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
      case2Loss1 π a ex1H Φ (Real.elu 1) dB p.ofLp θ_yz) := by
    have hrew : (fun p : EuclideanSpace ℝ (Case1ParamIdx 1 1) ↦
        case2Loss1 π a ex1H Φ (Real.elu 1) dB p.ofLp θ_yz) =
        fun p ↦ (1 / (1 : ℝ)) * ((∑ i : Fin π.steps,
          ((2 : ℝ) * (case1CtrlU π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a
              (case1CtrlU π (Real.elu 1) p.ofLp) (case1CtrlV π (Real.elu 1) p.ofLp)
              (dB 0) i.val)).ofLp 0 +
            (-1 : ℝ) * (case1CtrlV π (Real.elu 1) p.ofLp i (eulerMaruyamaState π a
              (case1CtrlU π (Real.elu 1) p.ofLp) (case1CtrlV π (Real.elu 1) p.ofLp)
              (dB 0) i.val)).ofLp (0, 0) -
            ((eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
              (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) i.val).ofLp 0 * (2 : ℝ) +
              (1 / 4 : ℝ) * (2 : ℝ) ^ 2 + (-1 : ℝ) ^ 2)) * (π.dt i : ℝ)) +
          Φ (eulerMaruyamaState π a (case1CtrlU π (Real.elu 1) p.ofLp)
            (case1CtrlV π (Real.elu 1) p.ofLp) (dB 0) π.steps)) := by
      ext p
      simp only [case2Loss1, dualPreFunc_apply, ex1H_mkPhase, Fin.sum_univ_one,
        case2Rollout, case1Rollout, eulerMaruyamaNode, Fin.val_castSucc, Fin.val_last,
        hY_c, hZ_c, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs,
        Nat.cast_one]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hrew]
    refine Differentiable.const_mul ((Differentiable.fun_sum fun i _ ↦ ?_).add hdiff_ex1Phi) _
    exact (((((hdiffU i).const_mul _).add ((hdiffV i).const_mul _)).sub
      ((((hX i.val 0).mul_const _).add (differentiable_const _)).add
        (differentiable_const _))).mul_const _)
  have hderiv_c2 : HasDerivAt (fun r : ℝ ↦ case2Loss1 π a ex1H Φ (Real.elu 1) dB
      (Function.update θ_uv idx r) θ_yz) (-1 / 2 : ℝ) (θ_uv idx) := by
    have heq : (fun r : ℝ ↦ case2Loss1 π a ex1H Φ (Real.elu 1) dB
        (Function.update θ_uv idx r) θ_yz) =
        fun r ↦ -1 - (3 / 2 : ℝ) * r + (1 / 2 : ℝ) * (3 + r) ^ 2 := by
      ext r; rw [hupd r]
      simp only [case2Loss1, dualPreFunc_apply, ex1H_mkPhase, Φ, ex1Phi_apply, Fin.sum_univ_one,
        case2Rollout, case1Rollout]
      change (1 / (1 : ℕ)) * (∑ i : Fin π.steps, (⟪case1CtrlU π (Real.elu 1) θ_yz i
        (em r i.castSucc), case1CtrlU π (Real.elu 1) (θ_r r) i (em r i.castSucc)⟫_ℝ +
        ⟪case1CtrlV π (Real.elu 1) θ_yz i (em r i.castSucc), case1CtrlV π (Real.elu 1) (θ_r r) i
        (em r i.castSucc)⟫_ℝ - (⟪em r i.castSucc, case1CtrlU π (Real.elu 1) θ_yz i
        (em r i.castSucc)⟫_ℝ + (1 / 4 : ℝ) * ‖case1CtrlU π (Real.elu 1) θ_yz i
        (em r i.castSucc)‖ ^ 2 + ‖case1CtrlV π (Real.elu 1) θ_yz i (em r i.castSucc)‖ ^ 2)) *
        (π.dt i : ℝ) + (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (1 *ᵥ (em r (Fin.last π.steps)).ofLp),
        em r (Fin.last π.steps)⟫_ℝ) = _
      simp only [hsum2, hX0 r, hX1 r, hX2 r, hU_r, hV_r, hY_c, hZ_c, hdt]
      simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]; ring
    have hθv : θ_uv idx = -2 := by simp [idx, θ_uv, θ_r, witnessBiasParam]
    rw [heq, hθv]
    convert (((hasDerivAt_const (-2 : ℝ) (-1 : ℝ)).sub
      ((hasDerivAt_id (-2 : ℝ)).const_mul (3 / 2 : ℝ))).add
      (((hasDerivAt_id (-2 : ℝ)).const_add 3).pow 2 |>.const_mul (1 / 2 : ℝ))) using 1
    all_goals first | rfl | norm_num
  refine ⟨hL2, hL1_eq, fun h ↦ adamStep_init_params_ne θ_uv _ idx
      (paramGradient_ne_zero_of_hasDerivAt (hdiff_c1 _) idx (by norm_num) hderiv_c1)
      (congrFun h idx),
    fun h ↦ by
      rw [alg2Step_fst] at h
      exact adamStep_init_params_ne θ_uv _ idx
        (paramGradient_ne_zero_of_hasDerivAt (hdiff_c2 _) idx (by norm_num) hderiv_c2)
        (congrFun h idx),
    hyz_stat⟩

end Papers.arxiv_2111_02636
end
end
