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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Recurrent Neural Network Architectures and Autonomous Lifting

This module formalizes the discrete-time RNN architectures, step transition maps, regularity
properties, and Jacobian formulas from Sections 3.1 and Appendix A.1 of Mikhaeil, Monfared, and
Durstewitz (`arXiv:2110.07238v3`):

- Non-autonomous to autonomous state-space lifting (`liftNonAut`), converting
  $x_{t+1} = F(x_t, t)$ on $\mathbb{R}^n$ into $z_{t+1} = G(z_t)$ on $\mathbb{R}^n \times
  \mathbb{N}$ (Appendix A.1.1, Eqs. (19) and (20),
  and Remark 2).
- Standard RNNs (`StandardRNN`), piecewise-linear RNNs (`PLRNN`) with diagonal autoregression,
  switching-region indicator matrices $D_{\Omega(z)}$ and $W_{\Omega(z)} = A + W D_{\Omega(z)}$
  (Eqs. (31) and (32)), Gated Recurrent Units (`GRUCell`, Eq. (52)),
  and the unified class `RNN` matching $\mathcal{R} = \{\mathrm{standardRNN}, \mathrm{PLRNN},
  \mathrm{GRU}, \mathrm{LSTM}\}$ via `NeuralNetwork.LstmCell` (Eq. (35),
  Eq. (36)).
- Unitary evolution RNNs (`UnitaryRNN`) over `Matrix.unitaryGroup (Fin M) ℂ` with the `modReLU`
  activation (Eq. (53)), including the proof that `modReLU` is globally $1$-Lipschitz
  whenever every bias coordinate satisfies $b_i \le 0$.

## Main declarations

- `Papers.arxiv_2110_07238.liftNonAut`, `Papers.arxiv_2110_07238.liftNonAut_iterate`:
  autonomous augmentation of a non-autonomous discrete-time dynamical system.
- `Papers.arxiv_2110_07238.StandardRNN`: standard RNN architecture, step map, and Fréchet
  derivative `StandardRNN.hasFDerivAt_step`.
- `Papers.arxiv_2110_07238.PLRNN`: piecewise-linear RNN architecture, active-region matrices
  `PLRNN.regionMatrix`, norm bound `PLRNN.norm_regionMatrix_le`, and local differentiability away
  from switching hyperplanes `PLRNN.hasFDerivAt_step_of_ne_zero`.
- `Papers.arxiv_2110_07238.lstmVecStep`: Euclidean-space bridge for `NeuralNetwork.LstmCell.step`
  and its $C^\infty$ smoothness (`contDiff_lstmVecStep`).
- `Papers.arxiv_2110_07238.GRUCell`: gated recurrent unit architecture and $C^\infty$ smoothness.
- `Papers.arxiv_2110_07238.RNN`: unified class $\mathcal{R}$ of RNN architectures.
- `Papers.arxiv_2110_07238.UnitaryRNN`, `Papers.arxiv_2110_07238.modReLUScalar`,
  `Papers.arxiv_2110_07238.lipschitzWith_modReLU_of_nonpos`: uRNN architecture and $1$-Lipschitz
  property for nonpositive biases $b_i \le 0$.

## Source correspondence

- `neurips_2022.tex` Appendix A.1.1, Eqs. (19) and (20) (lines
  1028--1041) and Remark 2 (lines 458--473): `liftNonAut`.
- `neurips_2022.tex` Section 3.1 (lines 240--270): `StandardRNN`.
- `neurips_2022.tex` Appendix A.1.3 (Eqs. (31) and (32),
  lines 1132--1160): `PLRNN`, `PLRNN.activeDiag`, `PLRNN.regionMatrix`.
- `neurips_2022.tex` Appendix A.1.4 (Eq. (35), Eq. (36),
  lines 1173--1222): `lstmVecStep` wrapping `NeuralNetwork.LstmCell`.
- `neurips_2022.tex` Appendix A.1.5 (Eq. (52), lines 1347--1366): `GRUCell`.
- `neurips_2022.tex` Appendix A.1.6 (Eq. (53), lines 1367--1391):
  `UnitaryRNN`, `modReLU`.

## Formalization notes

See `Papers/arxiv_2110_07238/README.md`, `ErrataCycleHyperplane.lean`, `ErrataCycleAndChaos.lean`,
and `ErrataUnitaryAndTruncation.lean` for statement discrepancies in `arXiv:2110.07238v3`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Set WithLp
open scoped Matrix.Norms.L2Operator

/-! ### Coordinate-to-Euclidean Conversion Helpers -/

section EuclideanHelpers

/-- Lift a continuous linear map on `Fin d → ℝ` across `EuclideanSpace.equiv` to
`EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toEuclideanEnd {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
    (L.comp (EuclideanSpace.equiv (Fin d) ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))

/-- Applying a real matrix `W` to a `EuclideanSpace ℝ (Fin d)` vector via `toEuclideanCLM` or
entrywise `mulVec` agrees with `(EuclideanSpace.equiv (Fin d) ℝ).symm (W *ᵥ x.ofLp)`. -/
lemma toEuclideanCLM_eq_symm_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) W x =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (W.mulVec x.ofLp) := by
  ext i
  rfl

/-- Lift a rectangular real matrix `B : Matrix (Fin m) (Fin n) ℝ` to a continuous linear map
between `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
noncomputable def matrixRectCLM {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).comp
    ((LinearMap.toContinuousLinearMap B.mulVecLin).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

lemma matrixRectCLM_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixRectCLM B x = (EuclideanSpace.equiv (Fin m) ℝ).symm (B.mulVec x.ofLp) := by
  rfl

/-- Apply a scalar function `f : ℝ → ℝ` coordinatewise on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def vecAct {d : ℕ} (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (NeuralNetwork.multidimAct f x.ofLp)

lemma vecAct_def {d : ℕ} (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecAct f x = (EuclideanSpace.equiv (Fin d) ℝ).symm
      (NeuralNetwork.multidimAct f x.ofLp) := by
  rfl

@[simp, grind =]
lemma vecAct_apply {d : ℕ} (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecAct f x i = f (x i) := by
  rfl

/-- `vecAct f` is differentiable at `x` with derivative `diagonal (fun i ↦ f' (x i))` whenever
`f` has derivative `f' (x i)` at each coordinate `x i`. -/
theorem hasFDerivAt_vecAct {d : ℕ} {f f' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, HasDerivAt f (f' (x i)) (x i)) :
    HasFDerivAt (vecAct f)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (x i))) x := by
  have hpi : HasFDerivAt (fun v : Fin d → ℝ ↦ fun i : Fin d ↦ f (v i))
      (ContinuousLinearMap.pi fun i ↦
        (f' (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) x.ofLp := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hcomp := (hf i).hasFDerivAt.comp x.ofLp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
    have hd :
        ContinuousLinearMap.toSpanSingleton ℝ (f' (x i)) ∘SL
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i =
        f' (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := by
      ext v
      simp [mul_comm]
    rwa [hd] at hcomp
  have hcomp := ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
    _ hpi).comp x (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.hasFDerivAt
  have hd :
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘SL
        ContinuousLinearMap.pi fun i ↦
          f' (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) ∘SL
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (x i)) := by
    ext v i
    simp [Matrix.mulVec_diagonal]
  rwa [hd] at hcomp

/-- If `f : ℝ → ℝ` is `ContDiff ℝ k`, then `vecAct f` is `ContDiff ℝ k` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_vecAct {d : ℕ} {k : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (vecAct (d := d) f) := by
  have hpi : ContDiff ℝ k (fun v : Fin d → ℝ ↦ NeuralNetwork.multidimAct f v) :=
    contDiff_pi.mpr fun i ↦ hf.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hpi).comp
    (EuclideanSpace.equiv (Fin d) ℝ).contDiff

end EuclideanHelpers

/-! ### Non-Autonomous to Autonomous Augmentation (Appendix A.1.1) -/

section NonAutonomousLifting

/-- Autonomous state-time augmentation `G (x, t) = (F x t, t + 1)` transforming a non-autonomous
discrete-time system `x_{t+1} = F x_t t` on `X` into an autonomous system on `X × ℕ`
(Appendix A.1.1, Eqs. (19) and (20)). -/
def liftNonAut {X : Type*} (F : X → ℕ → X) (z : X × ℕ) : X × ℕ :=
  (F z.1 z.2, z.2 + 1)

lemma liftNonAut_def {X : Type*} (F : X → ℕ → X) (z : X × ℕ) :
    liftNonAut F z = (F z.1 z.2, z.2 + 1) := by
  rfl

@[simp, grind =]
lemma liftNonAut_fst {X : Type*} (F : X → ℕ → X) (x : X) (t : ℕ) :
    (liftNonAut F (x, t)).1 = F x t := by
  rfl

@[simp, grind =]
lemma liftNonAut_snd {X : Type*} (F : X → ℕ → X) (x : X) (t : ℕ) :
    (liftNonAut F (x, t)).2 = t + 1 := by
  rfl

/-- Non-autonomous orbit recursion `nonAutOrbit F x₀ t₀ k` matching `x_{t₀ + k}`. -/
@[expose]
def nonAutOrbit {X : Type*} (F : X → ℕ → X) (x₀ : X) (t₀ : ℕ) : ℕ → X
  | 0 => x₀
  | k + 1 => F (nonAutOrbit F x₀ t₀ k) (t₀ + k)

@[simp, grind =]
lemma nonAutOrbit_zero {X : Type*} (F : X → ℕ → X) (x₀ : X) (t₀ : ℕ) :
    nonAutOrbit F x₀ t₀ 0 = x₀ := by
  rfl

@[simp, grind =]
lemma nonAutOrbit_succ {X : Type*} (F : X → ℕ → X) (x₀ : X) (t₀ k : ℕ) :
    nonAutOrbit F x₀ t₀ (k + 1) = F (nonAutOrbit F x₀ t₀ k) (t₀ + k) := by
  rfl

/-- Equivalence between `k` autonomous iterations of `liftNonAut F` from `(x₀, t₀)` and the
non-autonomous trajectory `nonAutOrbit F x₀ t₀ k` with time coordinate `t₀ + k`. -/
theorem liftNonAut_iterate {X : Type*} (F : X → ℕ → X) (x₀ : X) (t₀ k : ℕ) :
    (liftNonAut F)^[k] (x₀, t₀) = (nonAutOrbit F x₀ t₀ k, t₀ + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, liftNonAut_def, nonAutOrbit_succ]
    simp [Nat.add_assoc]

end NonAutonomousLifting

/-! ### Standard RNN Architecture (Section 3.1) -/

section StandardRNN

/-- A standard ("vanilla") recurrent neural network with hidden dimension `M`, input dimension `N`,
recurrent weight matrix `W`, input weight matrix `B`, bias vector `h`, and element-wise scalar
activation `act : ℝ → ℝ`: `z_t = act (W z_{t-1} + B s_t + h)`. -/
@[ext]
structure StandardRNN (N M : ℕ) where
  /-- Recurrent hidden-to-hidden weight matrix `W ∈ ℝ^{M × M}`. -/
  weight : Matrix (Fin M) (Fin M) ℝ
  /-- Input-to-hidden weight matrix `B ∈ ℝ^{M × N}`. -/
  inputWeight : Matrix (Fin M) (Fin N) ℝ
  /-- Bias vector `h ∈ ℝ^M`. -/
  bias : Fin M → ℝ
  /-- Coordinatewise scalar activation function `f : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace StandardRNN

/-- Pre-activation linear-affine argument `W z + B s + h` for `StandardRNN`. -/
@[expose]
noncomputable def preact {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight z +
    (EuclideanSpace.equiv (Fin M) ℝ).symm (rnn.inputWeight.mulVec s + rnn.bias)

lemma preact_def {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    rnn.preact s z = Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight z +
      (EuclideanSpace.equiv (Fin M) ℝ).symm (rnn.inputWeight.mulVec s + rnn.bias) := by
  rfl

@[simp, grind =]
lemma preact_apply {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    rnn.preact s z i =
      (rnn.weight.mulVec z.ofLp) i + (rnn.inputWeight.mulVec s) i + rnn.bias i := by
  simp only [preact, PiLp.add_apply, toEuclideanCLM_eq_symm_mulVec]
  exact (add_assoc _ _ _).symm

/-- Single-step state transition `z ↦ act (W z + B s + h)` for `StandardRNN`. -/
@[expose]
noncomputable def step {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  vecAct rnn.act (rnn.preact s z)

lemma step_def {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    rnn.step s z = vecAct rnn.act (rnn.preact s z) :=
  rfl

@[simp, grind =]
lemma step_apply {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    rnn.step s z i = rnn.act (rnn.preact s z i) :=
  rfl

/-- Exact Jacobian matrix `diag(f'(preact)) * W` of `rnn.step s` at state `z`. -/
noncomputable def jacobianMatrix {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i ↦ f' (rnn.preact s z i)) * rnn.weight

lemma jacobianMatrix_def {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    rnn.jacobianMatrix f' s z =
      Matrix.diagonal (fun i ↦ f' (rnn.preact s z i)) * rnn.weight := by rfl

/-- `rnn.preact s` is differentiable everywhere with derivative
`Matrix.toEuclideanCLM rnn.weight`. -/
theorem hasFDerivAt_preact {N M : ℕ} (rnn : StandardRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (rnn.preact s) (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight) z := by
  have h : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin M) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight w +
          (EuclideanSpace.equiv (Fin M) ℝ).symm (rnn.inputWeight.mulVec s + rnn.bias))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight) z :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).hasFDerivAt.add_const _
  exact h

/-- Exact Fréchet derivative of `StandardRNN.step` whenever `rnn.act` has derivative `f'` at each
coordinate of the pre-activation. -/
theorem hasFDerivAt_step {N M : ℕ} (rnn : StandardRNN N M) {f' : ℝ → ℝ}
    (s : Fin N → ℝ) {z : EuclideanSpace ℝ (Fin M)}
    (hf : ∀ i : Fin M, HasDerivAt rnn.act (f' (rnn.preact s z i)) (rnn.preact s z i)) :
    HasFDerivAt (rnn.step s)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z)) z := by
  have hcomp := (hasFDerivAt_vecAct hf).comp z (rnn.hasFDerivAt_preact s z)
  have hd :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)) ∘SL
        Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' s z) := by
    ext v i
    simp [jacobianMatrix, Matrix.mulVec_mulVec]
  rwa [hd] at hcomp

/-- When `rnn.act` is `ContDiff ℝ k`, `rnn.step s` is `ContDiff ℝ k` on
`EuclideanSpace ℝ (Fin M)`. -/
theorem contDiff_step {N M : ℕ} (rnn : StandardRNN N M) {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k rnn.act) (s : Fin N → ℝ) :
    ContDiff ℝ k (rnn.step s) := by
  have hp : ContDiff ℝ k (rnn.preact s) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).contDiff.add contDiff_const
  exact (contDiff_vecAct hact).comp hp

/-- When `rnn.act` is differentiable everywhere on `ℝ`, `rnn.step s` is differentiable everywhere
with `fderiv ℝ (rnn.step s) z = Matrix.toEuclideanCLM (rnn.jacobianMatrix (deriv rnn.act) s z)`. -/
theorem fderiv_step_of_differentiable {N M : ℕ} (rnn : StandardRNN N M)
    (hdiff : Differentiable ℝ rnn.act) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (rnn.step s) z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix (deriv rnn.act) s z) :=
  (rnn.hasFDerivAt_step s fun i ↦ (hdiff (rnn.preact s z i)).hasDerivAt).fderiv

/-- Operator-norm bound `‖fderiv ℝ (rnn.step s) z‖ ≤ ‖diag(f'(preact))‖ * ‖W‖` underlying
Corollary 1. -/
theorem norm_jacobianMatrix_le {N M : ℕ} (rnn : StandardRNN N M)
    (f' : ℝ → ℝ) (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    ‖rnn.jacobianMatrix f' s z‖ ≤
      ‖Matrix.diagonal (fun i ↦ f' (rnn.preact s z i))‖ * ‖rnn.weight‖ := by
  simpa [jacobianMatrix] using
    Matrix.l2_opNorm_mul (Matrix.diagonal (fun i ↦ f' (rnn.preact s z i))) rnn.weight

end StandardRNN

end StandardRNN

/-! ### Piecewise-Linear RNN (PLRNN, Appendix A.1.3) -/

section PLRNN

/-- Deterministic piecewise-linear RNN (Eq. (31)) with hidden dimension `M`, input
dimension `N`, diagonal autoregression vector `autoDiag : Fin M → ℝ` (forming `A = diag(autoDiag)`),
connection matrix `W : Matrix (Fin M) (Fin M) ℝ`, input weight `C : Matrix (Fin M) (Fin N) ℝ`,
and bias `bias : Fin M → ℝ`: `z_t = A z_{t-1} + W ReLU(z_{t-1}) + C s_t + h`. -/
@[ext]
structure PLRNN (N M : ℕ) where
  /-- Diagonal entries of the auto-regression matrix `A = diag(autoDiag)`. -/
  autoDiag : Fin M → ℝ
  /-- Connection weight matrix `W ∈ ℝ^{M × M}` (Appendix A.1.3). -/
  connWeight : Matrix (Fin M) (Fin M) ℝ
  /-- Input-to-hidden weight matrix `C ∈ ℝ^{M × N}`. -/
  inputWeight : Matrix (Fin M) (Fin N) ℝ
  /-- Bias vector `h ∈ ℝ^M`. -/
  bias : Fin M → ℝ

namespace PLRNN

/-- Diagonal autoregression matrix `A = Matrix.diagonal p.autoDiag`. -/
@[expose]
def autoMatrix {N M : ℕ} (p : PLRNN N M) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal p.autoDiag

lemma autoMatrix_def {N M : ℕ} (p : PLRNN N M) :
    p.autoMatrix = Matrix.diagonal p.autoDiag :=
  rfl

/-- Active-unit indicator vector `d_m(z) = 1` if `0 < z_m`, else `0` (Appendix A.1.3). -/
noncomputable def activeIndicator {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) : Fin M → ℝ :=
  fun m ↦ if 0 < z m then 1 else 0

@[simp, grind =]
lemma activeIndicator_apply {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    activeIndicator z m = if 0 < z m then 1 else 0 := by rfl

/-- Diagonal activation indicator matrix `D_{Ω(z)} = diag(d_1(z), ..., d_M(z))`. -/
noncomputable def activeDiag {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (activeIndicator z)

lemma activeDiag_def {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) :
    activeDiag z = Matrix.diagonal (activeIndicator z) := by rfl

/-- Region-dependent effective Jacobian matrix `W_{Ω(z)} = A + W * D_{Ω(z)}`
(Eq. (32)). -/
noncomputable def regionMatrix {N M : ℕ} (p : PLRNN N M)
    (z : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  p.autoMatrix + p.connWeight * activeDiag z

lemma regionMatrix_def {N M : ℕ} (p : PLRNN N M) (z : EuclideanSpace ℝ (Fin M)) :
    p.regionMatrix z = p.autoMatrix + p.connWeight * activeDiag z := by rfl

/-- Single-step deterministic PLRNN update `z ↦ A z + W ReLU(z) + C s + h`
(Eq. (31)). -/
noncomputable def step {N M : ℕ} (p : PLRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix z +
    Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight (vecAct NeuralNetwork.relu z) +
    (EuclideanSpace.equiv (Fin M) ℝ).symm (p.inputWeight.mulVec s + p.bias)

lemma step_def {N M : ℕ} (p : PLRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    p.step s z = Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix z +
      Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight (vecAct NeuralNetwork.relu z) +
      (EuclideanSpace.equiv (Fin M) ℝ).symm (p.inputWeight.mulVec s + p.bias) := by
  rfl

/-- Coordinatewise identity `ReLU(z_m) = d_m(z) * z_m`. -/
lemma relu_eq_activeIndicator_mul {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    NeuralNetwork.relu (z m) = activeIndicator z m * z m := by
  rw [NeuralNetwork.relu_def, activeIndicator_apply]
  by_cases hm : 0 < z m
  · simp [hm, max_eq_left hm.le]
  · simp [hm, max_eq_right (not_lt.mp hm)]

/-- Exact piecewise-linear matrix representation Eq. (32):
`p.step s z = W_{Ω(z)} z + C s + h`. -/
theorem step_eq_regionMatrix {N M : ℕ} (p : PLRNN N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    p.step s z = Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z) z +
      (EuclideanSpace.equiv (Fin M) ℝ).symm (p.inputWeight.mulVec s + p.bias) := by
  have hterm : Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight (vecAct NeuralNetwork.relu z) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (p.connWeight * activeDiag z) z := by
    simp only [toEuclideanCLM_eq_symm_mulVec, ← Matrix.mulVec_mulVec]
    congr 2
    ext j
    rw [activeDiag, Matrix.mulVec_diagonal]
    exact relu_eq_activeIndicator_mul z j
  simp [step_def, regionMatrix_def, hterm]

/-- The `ℓ²` operator norm of `activeDiag z` is at most `1`. -/
theorem norm_activeDiag_le_one {M : ℕ} (z : EuclideanSpace ℝ (Fin M)) :
    ‖activeDiag z‖ ≤ 1 := by
  rw [activeDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [activeIndicator_apply]
  split_ifs <;> simp

/-- Region-matrix norm bound Appendix A.1.3 (line 1159): `‖W_{Ω(z)}‖ ≤ ‖A‖ + ‖W‖`. -/
theorem norm_regionMatrix_le {N M : ℕ} (p : PLRNN N M) (z : EuclideanSpace ℝ (Fin M)) :
    ‖p.regionMatrix z‖ ≤ ‖p.autoMatrix‖ + ‖p.connWeight‖ := by
  rw [regionMatrix_def]
  calc ‖p.autoMatrix + p.connWeight * activeDiag z‖
      ≤ ‖p.autoMatrix‖ + ‖p.connWeight * activeDiag z‖ := norm_add_le _ _
    _ ≤ ‖p.autoMatrix‖ + ‖p.connWeight‖ * ‖activeDiag z‖ := by
        grw [Matrix.l2_opNorm_mul]
    _ ≤ ‖p.autoMatrix‖ + ‖p.connWeight‖ * 1 := by
        grw [norm_activeDiag_le_one z]
    _ = ‖p.autoMatrix‖ + ‖p.connWeight‖ := by rw [mul_one]

/-- `p.step s` is continuous on `EuclideanSpace ℝ (Fin M)`. -/
theorem continuous_step {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ) :
    Continuous (p.step s) := by
  have hrelu : Continuous (vecAct (d := M) NeuralNetwork.relu) :=
    ((EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp
      (NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu)).comp
      (EuclideanSpace.equiv (Fin M) ℝ).continuous
  exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix).continuous).add
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight).continuous.comp hrelu)).add
    continuous_const

/-- Away from the switching hyperplanes (`∀ m, z m ≠ 0`), `activeDiag` is locally constant on an
open neighborhood of `z`, so `p.step s` is locally affine and hence differentiable at `z` with
exact Fréchet derivative `Matrix.toEuclideanCLM (p.regionMatrix z)`. -/
theorem hasFDerivAt_step_of_ne_zero {N M : ℕ} (p : PLRNN N M)
    (s : Fin N → ℝ) {z : EuclideanSpace ℝ (Fin M)} (hz : ∀ m : Fin M, z m ≠ 0) :
    HasFDerivAt (p.step s) (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)) z := by
  let U : Set (EuclideanSpace ℝ (Fin M)) :=
    ⋂ m : Fin M, if 0 < z m then {w | 0 < w m} else {w | w m < 0}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun m ↦ ?_
    split_ifs
    · exact isOpen_lt continuous_const ((continuous_apply m).comp
        (EuclideanSpace.equiv (Fin M) ℝ).continuous)
    · exact isOpen_lt ((continuous_apply m).comp
        (EuclideanSpace.equiv (Fin M) ℝ).continuous) continuous_const
  have hzU : z ∈ U := by
    refine mem_iInter.mpr fun m ↦ ?_
    split_ifs with hm
    · exact hm
    · exact lt_of_le_of_ne (not_lt.mp hm) (hz m)
  have heq : ∀ w ∈ U, p.step s w =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z) w +
        (EuclideanSpace.equiv (Fin M) ℝ).symm (p.inputWeight.mulVec s + p.bias) := by
    intro w hw
    rw [step_eq_regionMatrix]
    have hdiag : activeDiag w = activeDiag z := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [activeDiag, Matrix.diagonal_apply_eq, activeIndicator_apply]
        have hwm := mem_iInter.mp hw i
        by_cases hzm : 0 < z i
        · simp only [hzm, ↓reduceIte, Set.mem_ofPred_eq] at hwm
          simp [hzm, hwm]
        · simp only [hzm, ↓reduceIte, Set.mem_ofPred_eq] at hwm
          have hwm' : ¬ (0 < w i) := not_lt.mpr hwm.le
          simp [hzm, hwm']
      · simp [activeDiag, hij]
    rw [regionMatrix_def, regionMatrix_def, hdiag]
  have haff : HasFDerivAt
      (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z) w +
        (EuclideanSpace.equiv (Fin M) ℝ).symm (p.inputWeight.mulVec s + p.bias))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)) z :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix z)).hasFDerivAt.add_const _
  exact haff.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq)

end PLRNN

end PLRNN

/-! ### LSTM Bridge (`NeuralNetwork.LstmCell`) and GRU Architecture -/

section LSTMAndGRU

/-- Isometry equivalence identifying `EuclideanSpace ℝ (Fin M ⊕ Fin M)` with the product
`(Fin M → ℝ) × (Fin M → ℝ)` used by `NeuralNetwork.LstmCell`. -/
@[expose]
noncomputable def lstmPairEquiv (M : ℕ) :
    EuclideanSpace ℝ (Fin M ⊕ Fin M) ≃L[ℝ] (Fin M → ℝ) × (Fin M → ℝ) :=
  let lin : EuclideanSpace ℝ (Fin M ⊕ Fin M) ≃ₗ[ℝ] (Fin M → ℝ) × (Fin M → ℝ) :=
    { toFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun i ↦ z (Sum.inr i))
      invFun := fun p ↦ (EuclideanSpace.equiv (Fin M ⊕ Fin M) ℝ).symm (Sum.elim p.1 p.2)
      left_inv := fun z ↦ by
        ext x
        cases x <;> rfl
      right_inv := fun p ↦ by
        ext i <;> rfl
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  lin.toContinuousLinearEquiv

@[simp, grind =]
lemma lstmPairEquiv_apply_fst {M : ℕ} (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (i : Fin M) :
    (lstmPairEquiv M z).1 i = z (Sum.inl i) := by
  rfl

@[simp, grind =]
lemma lstmPairEquiv_apply_snd {M : ℕ} (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (i : Fin M) :
    (lstmPairEquiv M z).2 i = z (Sum.inr i) := by
  rfl

@[simp, grind =]
lemma lstmPairEquiv_symm_inl {M : ℕ} (hc : (Fin M → ℝ) × (Fin M → ℝ)) (i : Fin M) :
    ((lstmPairEquiv M).symm hc) (Sum.inl i) = hc.1 i := by
  rfl

@[simp, grind =]
lemma lstmPairEquiv_symm_inr {M : ℕ} (hc : (Fin M → ℝ) × (Fin M → ℝ)) (i : Fin M) :
    ((lstmPairEquiv M).symm hc) (Sum.inr i) = hc.2 i := by
  rfl

/-- LSTM transition map Eq. (36) on `EuclideanSpace ℝ (Fin M ⊕ Fin M)` induced by the
canonical `PaperLib` carrier `NeuralNetwork.LstmCell N M`. -/
noncomputable def lstmVecStep {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
  (lstmPairEquiv M).symm (cell.step s (lstmPairEquiv M z))

lemma lstmVecStep_def {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    lstmVecStep cell s z = (lstmPairEquiv M).symm (cell.step s (lstmPairEquiv M z)) := by
  rfl

/-- For every `NeuralNetwork.LstmCell` and input `s`, `lstmVecStep cell s` is $C^\infty$
(`ContDiff ℝ k` for every `k`). -/
theorem contDiff_lstmVecStep {N M : ℕ} (cell : NeuralNetwork.LstmCell N M)
    {k : WithTop ℕ∞} (s : Fin N → ℝ) :
    ContDiff ℝ k (lstmVecStep cell s) :=
  (lstmPairEquiv M).symm.contDiff.comp
    ((cell.contDiff_step s).comp (lstmPairEquiv M).contDiff)

/-- Gated Recurrent Unit (GRU) cell (Eq. (52), lines 1351--1365) with hidden dimension `M`
and input dimension `N`. -/
@[ext]
structure GRUCell (N M : ℕ) where
  /-- Update gate input weights `W_z ∈ ℝ^{M × N}`. -/
  updateIn : Matrix (Fin M) (Fin N) ℝ
  /-- Update gate recurrent weights `U_z ∈ ℝ^{M × M}`. -/
  updateRec : Matrix (Fin M) (Fin M) ℝ
  /-- Update gate bias `b_z ∈ ℝ^M`. -/
  updateBias : Fin M → ℝ
  /-- Reset gate input weights `W_r ∈ ℝ^{M × N}`. -/
  resetIn : Matrix (Fin M) (Fin N) ℝ
  /-- Reset gate recurrent weights `U_r ∈ ℝ^{M × M}`. -/
  resetRec : Matrix (Fin M) (Fin M) ℝ
  /-- Reset gate bias `b_r ∈ ℝ^M`. -/
  resetBias : Fin M → ℝ
  /-- Candidate state input weights `W_h ∈ ℝ^{M × N}`. -/
  candIn : Matrix (Fin M) (Fin N) ℝ
  /-- Candidate state recurrent weights `U_h ∈ ℝ^{M × M}`. -/
  candRec : Matrix (Fin M) (Fin M) ℝ
  /-- Candidate state bias `b_h ∈ ℝ^M`. -/
  candBias : Fin M → ℝ

namespace GRUCell

/-- Update gate `z_t = σ(W_z s + U_z h + b_z)`. -/
@[expose]
noncomputable def updateGate {N M : ℕ} (g : GRUCell N M)
    (s : Fin N → ℝ) (h : EuclideanSpace ℝ (Fin M)) : Fin M → ℝ :=
  fun i ↦ Real.sigmoid ((g.updateIn.mulVec s) i + (g.updateRec.mulVec h.ofLp) i + g.updateBias i)

/-- Reset gate `r_t = σ(W_r s + U_r h + b_r)`. -/
@[expose]
noncomputable def resetGate {N M : ℕ} (g : GRUCell N M)
    (s : Fin N → ℝ) (h : EuclideanSpace ℝ (Fin M)) : Fin M → ℝ :=
  fun i ↦ Real.sigmoid ((g.resetIn.mulVec s) i + (g.resetRec.mulVec h.ofLp) i + g.resetBias i)

/-- Single-step GRU state transition (Eq. (52)):
`h_t = (1 - z_t) ⊙ tanh(W_h s_t + U_h (r_t ⊙ h_{t-1}) + b_h) + z_t ⊙ h_{t-1}`. -/
@[expose]
noncomputable def step {N M : ℕ} (g : GRUCell N M)
    (s : Fin N → ℝ) (h : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (EuclideanSpace.equiv (Fin M) ℝ).symm fun i ↦
    let zt := g.updateGate s h i
    let rt := fun j ↦ g.resetGate s h j * h j
    let cand := Real.tanh ((g.candIn.mulVec s) i + (g.candRec.mulVec rt) i + g.candBias i)
    (1 - zt) * cand + zt * h i

lemma step_apply {N M : ℕ} (g : GRUCell N M)
    (s : Fin N → ℝ) (h : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    g.step s h i = (1 - g.updateGate s h i) *
        Real.tanh ((g.candIn.mulVec s) i +
          (g.candRec.mulVec fun j ↦ g.resetGate s h j * h j) i + g.candBias i) +
      g.updateGate s h i * h i :=
  rfl

private lemma contDiff_coord {M : ℕ} {k : WithTop ℕ∞} (i : Fin M) :
    ContDiff ℝ k (fun h : EuclideanSpace ℝ (Fin M) ↦ h i) :=
  (contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) i).comp (EuclideanSpace.equiv (Fin M) ℝ).contDiff

private lemma contDiff_mulVec_coord {M P : ℕ} {k : WithTop ℕ∞}
    (W : Matrix (Fin M) (Fin P) ℝ) {u : EuclideanSpace ℝ (Fin M) → Fin P → ℝ}
    (hu : ∀ j, ContDiff ℝ k (fun h ↦ u h j)) (i : Fin M) :
    ContDiff ℝ k (fun h ↦ (W.mulVec (u h)) i) := by
  change ContDiff ℝ k fun h ↦ ∑ j : Fin P, W i j * u h j
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hu j)

/-- For every `GRUCell` and fixed input `s`, `g.step s` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_step {N M : ℕ} (g : GRUCell N M) {k : WithTop ℕ∞} (s : Fin N → ℝ) :
    ContDiff ℝ k (g.step s) := by
  have hz : ∀ i, ContDiff ℝ k (fun h ↦ g.updateGate s h i) := fun i ↦
    (contDiff_sigmoid.of_le le_top).comp <| (contDiff_const.add
      (contDiff_mulVec_coord g.updateRec (fun j ↦ contDiff_coord j) i)).add contDiff_const
  have hr : ∀ j, ContDiff ℝ k (fun h ↦ g.resetGate s h j * h j) := fun j ↦
    ((contDiff_sigmoid.of_le le_top).comp <| (contDiff_const.add
      (contDiff_mulVec_coord g.resetRec (fun l ↦ contDiff_coord l) j)).add contDiff_const).mul
      (contDiff_coord j)
  refine (EuclideanSpace.equiv (Fin M) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hcand : ContDiff ℝ k (fun h ↦ Real.tanh ((g.candIn.mulVec s) i +
      (g.candRec.mulVec fun j ↦ g.resetGate s h j * h j) i + g.candBias i)) :=
    Real.contDiff_tanh.comp <| (contDiff_const.add (contDiff_mulVec_coord g.candRec hr i)).add
      contDiff_const
  exact ((contDiff_const.sub (hz i)).mul hcand).add ((hz i).mul (contDiff_coord i))

/-- Every `GRUCell` step map is everywhere differentiable on `EuclideanSpace ℝ (Fin M)`. -/
theorem differentiable_step {N M : ℕ} (g : GRUCell N M) (s : Fin N → ℝ) :
    Differentiable ℝ (g.step s) :=
  (g.contDiff_step (k := 1) s).differentiable (by simp)

end GRUCell

/-! ### Unified RNN Class $\mathcal{R}$ -/

/-- Unified inductive representation of the four recurrent architectures
$\mathcal{R} = \{\mathrm{standardRNN}, \mathrm{PLRNN}, \mathrm{GRU}, \mathrm{LSTM}\}$
considered in Mikhaeil, Monfared, and Durstewitz (Section 3.2, line 374). -/
inductive RNN (N M : ℕ) : Type
  /-- Standard (vanilla) RNN. -/
  | standard : StandardRNN N M → RNN N M
  /-- Piecewise-linear RNN (PLRNN). -/
  | plrnn : PLRNN N M → RNN N M
  /-- Gated Recurrent Unit (GRU). -/
  | gru : GRUCell N M → RNN N M
  /-- Long Short-Term Memory (LSTM) cell from `PaperLib`. -/
  | lstm : NeuralNetwork.LstmCell N M → RNN N M

namespace RNN

/-- State-space index type associated with an `RNN N M` architecture (`Fin M` for standard RNN,
PLRNN, and GRU; `Fin M ⊕ Fin M` for `(h_t, c_t)` in an LSTM). -/
abbrev stateIndex {N M : ℕ} : RNN N M → Type
  | .lstm _ => Fin M ⊕ Fin M
  | _ => Fin M

/-- Single-step state transition `r.step s : EuclideanSpace ℝ r.stateIndex → ...` of `r : RNN N M`
on input vector `s : Fin N → ℝ`. -/
noncomputable def step {N M : ℕ} :
    (r : RNN N M) → (Fin N → ℝ) →
      EuclideanSpace ℝ (r.stateIndex) → EuclideanSpace ℝ (r.stateIndex)
  | .standard rnn => rnn.step
  | .plrnn p => p.step
  | .gru g => g.step
  | .lstm cell => lstmVecStep cell

@[simp, grind =]
lemma step_standard {N M : ℕ} (rnn : StandardRNN N M) :
    (RNN.standard rnn).step = rnn.step := by rfl

@[simp, grind =]
lemma step_plrnn {N M : ℕ} (p : PLRNN N M) :
    (RNN.plrnn p).step = p.step := by rfl

@[simp, grind =]
lemma step_gru {N M : ℕ} (g : GRUCell N M) :
    (RNN.gru g).step = g.step := by rfl

@[simp, grind =]
lemma step_lstm {N M : ℕ} (cell : NeuralNetwork.LstmCell N M) :
    (RNN.lstm cell).step = lstmVecStep cell := by rfl

/-- Every architecture in `RNN` defines a continuous transition map when standard RNN activation
is continuous. -/
theorem continuous_step {N M : ℕ} (r : RNN N M)
    (hact : ∀ rnn : StandardRNN N M, r = .standard rnn → Continuous rnn.act) (s : Fin N → ℝ) :
    Continuous (r.step s) := by
  cases r with
  | standard rnn =>
    have hc := hact rnn rfl
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin M) ↦
        vecAct rnn.act (rnn.preact s z)) :=
      ((EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp
        ((NeuralNetwork.continuous_multidimAct hc).comp
          (EuclideanSpace.equiv (Fin M) ℝ).continuous)).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) rnn.weight).continuous.add continuous_const)
    exact hcont
  | plrnn p => exact p.continuous_step s
  | gru g => exact (g.contDiff_step (k := 0) s).continuous
  | lstm cell => exact (contDiff_lstmVecStep cell (k := 0) s).continuous

end RNN

/-- `Fintype` instance for the dependent state index type `r.stateIndex` of `r : RNN N M`. -/
scoped instance instFintypeRNNStateIndex {N M : ℕ} (r : RNN N M) : Fintype r.stateIndex := by
  cases r <;> infer_instance

/-- `DecidableEq` instance for the dependent state index type `r.stateIndex` of `r : RNN N M`. -/
scoped instance instDecidableEqRNNStateIndex {N M : ℕ} (r : RNN N M) :
    DecidableEq r.stateIndex := by
  cases r <;> infer_instance

end LSTMAndGRU

/-! ### Unitary Evolution RNN (`uRNN`, Appendix A.1.6) -/

section UnitaryRNN

/-- Scalar `modReLU` activation Eq. (53) (line 1379):
`σ_b(z) = (‖z‖ + b) * (z / ‖z‖)` if `0 ≤ ‖z‖ + b` and `z ≠ 0`, else `0`. -/
noncomputable def modReLUScalar (b : ℝ) (z : ℂ) : ℂ :=
  if 0 ≤ ‖z‖ + b then (if z = 0 then 0 else ((‖z‖ + b : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) else 0

lemma modReLUScalar_def (b : ℝ) (z : ℂ) :
    modReLUScalar b z =
      if 0 ≤ ‖z‖ + b then (if z = 0 then 0 else ((‖z‖ + b : ℝ) : ℂ) * (z / (‖z‖ : ℂ))) else 0 := by
  rfl

@[simp, grind =]
lemma modReLUScalar_zero (b : ℝ) : modReLUScalar b 0 = 0 := by
  simp [modReLUScalar]

lemma modReLUScalar_eq_of_neg {b : ℝ} {z : ℂ} (hz : ‖z‖ + b < 0) :
    modReLUScalar b z = 0 := by
  simp [modReLUScalar, not_le.mpr hz]

lemma modReLUScalar_eq_of_pos {b : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hzb : 0 ≤ ‖z‖ + b) :
    modReLUScalar b z = ((‖z‖ + b : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
  simp [modReLUScalar, hz0, hzb]

@[simp, grind =]
lemma modReLUScalar_zero_bias (z : ℂ) : modReLUScalar 0 z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [modReLUScalar_eq_of_pos hz (by simp [norm_nonneg]), add_zero]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact mul_div_cancel₀ z hnorm

/-- Norm formula `‖modReLUScalar b z‖ = ‖z‖ + b` when `z ≠ 0` and `0 ≤ ‖z‖ + b`. -/
lemma norm_modReLUScalar_of_pos {b : ℝ} {z : ℂ} (hz0 : z ≠ 0) (hzb : 0 ≤ ‖z‖ + b) :
    ‖modReLUScalar b z‖ = ‖z‖ + b := by
  rw [modReLUScalar_eq_of_pos hz0 hzb, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hzb, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz0), mul_one]

/-- When `b ≤ 0`, `modReLUScalar b` is globally `1`-Lipschitz on `ℂ` (being the proximal operator
of `|b| * ‖·‖`). -/
theorem dist_modReLUScalar_le_of_nonpos {b : ℝ} (hb : b ≤ 0) (u v : ℂ) :
    ‖modReLUScalar b u - modReLUScalar b v‖ ≤ ‖u - v‖ := by
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · simp
  have hsub_le_norm : ∀ x y : ℂ, |‖x‖ - ‖y‖| ≤ ‖x - y‖ := fun x y ↦ abs_norm_sub_norm_le x y
  by_cases hub : 0 ≤ ‖u‖ + b <;> by_cases hvb : 0 ≤ ‖v‖ + b
  · have hu0 : u ≠ 0 := by intro h; subst h; simp at hub; linarith
    have hv0 : v ≠ 0 := by intro h; subst h; simp at hvb; linarith
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hre : ‖u - v‖ ^ 2 - ‖modReLUScalar b u - modReLUScalar b v‖ ^ 2 =
        (-b) * (‖u‖ + ‖v‖ + b) *
          (2 - 2 * ((u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖))) := by
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq u
      have hv_sq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq v
      have hsub_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        nlinarith [hu_sq, hv_sq]
      let au := (‖u‖ + b) / ‖u‖
      let av := (‖v‖ + b) / ‖v‖
      have hfu : modReLUScalar b u = (au : ℂ) * u := by
        rw [modReLUScalar_eq_of_pos hu0 hub]; simp only [au, Complex.ofReal_div]; ring
      have hfv : modReLUScalar b v = (av : ℂ) * v := by
        rw [modReLUScalar_eq_of_pos hv0 hvb]; simp only [av, Complex.ofReal_div]; ring
      have hdiff_sq : ‖modReLUScalar b u - modReLUScalar b v‖ ^ 2 =
          (‖u‖ + b) ^ 2 + (‖v‖ + b) ^ 2 - 2 * au * av * (u.re * v.re + u.im * v.im) := by
        rw [hfu, hfv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        have h1 : au * ‖u‖ = ‖u‖ + b := div_mul_cancel₀ _ hu_pos.ne'
        have h2 : av * ‖v‖ = ‖v‖ + b := div_mul_cancel₀ _ hv_pos.ne'
        nlinarith [hu_sq, hv_sq, sq_nonneg au, sq_nonneg av]
      rw [hsub_sq, hdiff_sq]
      dsimp only [au, av]
      field_simp [hu_pos.ne', hv_pos.ne']
      ring
    have hcs : u.re * v.re + u.im * v.im ≤ ‖u‖ * ‖v‖ := by
      have hsq : (u.re * v.re + u.im * v.im) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
          simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq u
        have hv_sq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
          simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq v
        nlinarith [sq_nonneg (u.re * v.im - u.im * v.re), hu_sq, hv_sq]
      nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    have hdot_le : (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) ≤ 1 :=
      div_le_one_of_le₀ hcs (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    have hnonneg : 0 ≤ (-b) * (‖u‖ + ‖v‖ + b) *
        (2 - 2 * ((u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖))) := by
      refine mul_nonneg (mul_nonneg (neg_nonneg.mpr hb) (by linarith [hub, hvb, hb])) ?_
      linarith
    linarith [hre, hnonneg]
  · rw [modReLUScalar_eq_of_neg (not_le.mp hvb), sub_zero]
    by_cases hu0 : u = 0
    · simp [hu0, norm_nonneg]
    · rw [norm_modReLUScalar_of_pos hu0 hub]
      have hv_lt : ‖v‖ < -b := by linarith [not_le.mp hvb]
      have h1 : ‖u‖ + b ≤ ‖u‖ - ‖v‖ := by linarith
      exact h1.trans ((le_abs_self _).trans (hsub_le_norm u v))
  · rw [modReLUScalar_eq_of_neg (not_le.mp hub), zero_sub, norm_neg]
    by_cases hv0 : v = 0
    · simp [hv0, norm_nonneg]
    · rw [norm_modReLUScalar_of_pos hv0 hvb]
      have hu_lt : ‖u‖ < -b := by linarith [not_le.mp hub]
      have h1 : ‖v‖ + b ≤ ‖v‖ - ‖u‖ := by linarith
      exact h1.trans (by simpa [norm_sub_rev] using (le_abs_self _).trans (hsub_le_norm v u))
  · rw [modReLUScalar_eq_of_neg (not_le.mp hub), modReLUScalar_eq_of_neg (not_le.mp hvb),
      sub_zero, norm_zero]
    exact norm_nonneg _

/-- Coordinatewise complex `modReLU` map `EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)`. -/
noncomputable def modReLU {M : ℕ} (b : Fin M → ℝ)
    (z : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  (EuclideanSpace.equiv (Fin M) ℂ).symm fun i ↦ modReLUScalar (b i) (z i)

@[simp, grind =]
lemma modReLU_apply {M : ℕ} (b : Fin M → ℝ) (z : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    modReLU b z i = modReLUScalar (b i) (z i) := by
  rfl

/-- When `∀ i, b i ≤ 0`, `modReLU b` is globally `1`-Lipschitz on `EuclideanSpace ℂ (Fin M)`. -/
theorem lipschitzWith_modReLU_of_nonpos {M : ℕ} {b : Fin M → ℝ} (hb : ∀ i, b i ≤ 0) :
    LipschitzWith 1 (modReLU b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := dist_modReLUScalar_le_of_nonpos (hb i) (x i) (y i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa using hi)

/-- Unitary evolution RNN (Eq. (53), Appendix A.1.6):
`z_t = modReLU b (W z_{t-1} + V s_t)` with unitary matrix `W ∈ U(M)`. -/
@[ext]
structure UnitaryRNN (N M : ℕ) where
  /-- Unitary recurrence matrix `W ∈ U(M)`. -/
  recWeight : Matrix.unitaryGroup (Fin M) ℂ
  /-- Input weight matrix `V ∈ ℂ^{M × N}`. -/
  inputWeight : Matrix (Fin M) (Fin N) ℂ
  /-- Bias vector `b ∈ ℝ^M`. -/
  bias : Fin M → ℝ

namespace UnitaryRNN

/-- Single-step uRNN update `z ↦ modReLU b (W z + V s)` on `EuclideanSpace ℂ (Fin M)`. -/
noncomputable def step {N M : ℕ} (u : UnitaryRNN N M)
    (s : Fin N → ℂ) (z : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  modReLU u.bias
    (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight z +
      (EuclideanSpace.equiv (Fin M) ℂ).symm (u.inputWeight.mulVec s))

lemma step_def {N M : ℕ} (u : UnitaryRNN N M)
    (s : Fin N → ℂ) (z : EuclideanSpace ℂ (Fin M)) :
    u.step s z = modReLU u.bias
      (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight z +
        (EuclideanSpace.equiv (Fin M) ℂ).symm (u.inputWeight.mulVec s)) := by rfl

/-- For `∀ i, u.bias i ≤ 0`, `u.step s` is globally `1`-Lipschitz in `z` on
`EuclideanSpace ℂ (Fin M)`. -/
theorem lipschitzWith_step_of_nonpos {N M : ℕ} (u : UnitaryRNN N M)
    (hb : ∀ i, u.bias i ≤ 0) (s : Fin N → ℂ) :
    LipschitzWith 1 (u.step s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, step_def, step_def]
  have h1 := (lipschitzWith_modReLU_of_nonpos hb).dist_le_mul
    (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight x +
      (EuclideanSpace.equiv (Fin M) ℂ).symm (u.inputWeight.mulVec s))
    (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight y +
      (EuclideanSpace.equiv (Fin M) ℂ).symm (u.inputWeight.mulVec s))
  rw [NNReal.coe_one, one_mul, dist_add_right] at h1
  have h2 : dist (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight x)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight y) = dist x y :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv u.recWeight).dist_map x y
  exact h1.trans_eq h2

end UnitaryRNN

end UnitaryRNN

/-! ### Non-Degenerate Architectural Instantiations (M = 2) -/

section ArchitecturalWitnesses

/-- Concrete 2D `StandardRNN` with `Real.tanh` activation (`N = 1`, `M = 2`). -/
noncomputable def sampleStandardTanhRNN : StandardRNN 1 2 where
  weight := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
  inputWeight := Matrix.of fun _ _ ↦ 1
  bias := fun _ ↦ 0
  act := Real.tanh

/-- Concrete 2D `PLRNN` (`N = 1`, `M = 2`). -/
noncomputable def samplePLRNN : PLRNN 1 2 where
  autoDiag := fun _ ↦ (1 / 4 : ℝ)
  connWeight := Matrix.of fun i j ↦ if i = j then (1 / 4 : ℝ) else 0
  inputWeight := Matrix.of fun _ _ ↦ 0
  bias := fun _ ↦ 0

/-- Concrete 2D `GRUCell` (`N = 1`, `M = 2`). -/
noncomputable def sampleGRUCell : GRUCell 1 2 where
  updateIn := 0
  updateRec := 0
  updateBias := 0
  resetIn := 0
  resetRec := 0
  resetBias := 0
  candIn := 0
  candRec := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
  candBias := 0

/-- Concrete 2D `UnitaryRNN` with nonpositive bias (`N = 1`, `M = 2`). -/
def sampleUnitaryRNN : UnitaryRNN 1 2 where
  recWeight := 1
  inputWeight := 0
  bias := fun _ ↦ -1

/-- Concrete 2D `NeuralNetwork.LstmCell` (`N = 1`, `M = 2`). -/
noncomputable def sampleLstmCell : NeuralNetwork.LstmCell 1 2 where
  inputGate := ⟨0, 0, 0⟩
  forgetGate := ⟨0, 0, 0⟩
  cellGate := ⟨0, Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0, 0⟩
  outputGate := ⟨0, 0, 0⟩

/-- All concrete RNN architecture structures (`StandardRNN`, `PLRNN`, `GRUCell`,
`NeuralNetwork.LstmCell`, `UnitaryRNN`, and `RNN`) are jointly inhabited on nontrivial `M = 2`
instances with verified regularity and Lipschitz properties. -/
theorem exists_nontrivial_rnn_architectures :
    Differentiable ℝ (sampleStandardTanhRNN.step 0) ∧
    ‖samplePLRNN.regionMatrix (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4 ∧
    Differentiable ℝ (sampleGRUCell.step 0) ∧
    Differentiable ℝ (lstmVecStep sampleLstmCell 0) ∧
    LipschitzWith 1 (sampleUnitaryRNN.step 0) ∧
    Continuous ((RNN.plrnn samplePLRNN).step 0) := by
  refine ⟨(sampleStandardTanhRNN.contDiff_step (k := 1) Real.contDiff_tanh 0).differentiable
      (by simp), ?_, sampleGRUCell.differentiable_step 0,
    (contDiff_lstmVecStep (k := 1) sampleLstmCell 0).differentiable (by simp),
    sampleUnitaryRNN.lipschitzWith_step_of_nonpos (fun _ ↦ by simp [sampleUnitaryRNN]) 0,
    (RNN.plrnn samplePLRNN).continuous_step (fun _ h ↦ by cases h) 0⟩
  have hrm : samplePLRNN.regionMatrix (0 : EuclideanSpace ℝ (Fin 2)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
    ext i j
    simp [samplePLRNN, PLRNN.regionMatrix, PLRNN.autoMatrix, PLRNN.activeDiag,
      PLRNN.activeIndicator, Matrix.diagonal, Matrix.mul_apply]
  rw [hrm, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ ?_
  norm_num

end ArchitecturalWitnesses

end Papers.arxiv_2110_07238
