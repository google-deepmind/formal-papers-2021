module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chang, Liu Liu, Tieyong Zeng, "Finite
   Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs", arXiv:2104.09625,
   https://arxiv.org/abs/2104.09625. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2104_09625.Defs
public import Papers.arxiv_2104_09625.DifferentialAndIntegral
public import Papers.arxiv_2104_09625.Examples

/-!
# Finite Difference Nets: Benchmark Neural Network Architectures

Formalization of the neural network architectures, initialization schemes, and rollout/optimality
instantiations from Section 3 of Cheng Chang, Liu Liu, and Tieyong Zeng, *Finite Difference Nets:
A Deep Recurrent Framework for Solving Evolution PDEs* (`arXiv:2104.09625`, `CC0 1.0`):

1. **One-way wave network** (Section 3.1): `oneWayWaveNet` (`3`-layer network with `100` hidden
   units per hidden layer), non-degenerate grid instantiation `oneWayWaveNetExample` (`[101, 100,
   100, 101]`), and global optimality `isMinOn_diffLossDiscrete_oneWayWaveNetExample`.
2. **Identity initializations and single-model Euler network** (Sections 3.2–3.3):
   - `idMatrixNet` and `idReluNet` (`NeuralNetwork.ANN.idRelu`) with rollout invariance theorems
     `fdNetRollout_idMatrixNet` and `fdNetRollout_idReluNet`.
   - `eulerSingleNet` (`300 → 330 → 300`), concrete instantiation `eulerSingleNetExample`,
     rollout identity `fdNetRollout_eulerSingleNetExample_id`, and Lipschitz error bound
     `norm_fdNetRollout_eulerSingleNetExample_sub_le`.
3. **Multi-network Euler model** (Section 3.3): `EulerMultiNet inDim` (3 independent
   `inDim → 1024 → 100` subnetworks for density, velocity, and pressure, parameterizing the
   underspecified input dimension `inDim` to cover both uncoupled `100`-dimensional and coupled
   `300`-dimensional inputs), parameter count `EulerMultiNet.paramCount_eq`, primitive/conservative
   realizations `EulerMultiNet.realizePrim`, `EulerMultiNet.realizeCons`,
   `EulerMultiNet.realizePrimCoupled`, `EulerMultiNet.realizeConsCoupled`, continuity
   `EulerMultiNet.continuous_realizePrim`, equation-of-state recovery
   `EulerMultiNet.eulerPressureOfCons_realizeCons`, admissibility
   `EulerMultiNet.mem_eulerAdmissibleSet_realizeCons`, concrete instantiations
   `eulerMultiNetExample : EulerMultiNet 100` and
   `eulerMultiNetCoupledExample : EulerMultiNet 300`, and admissibility theorems
   `eulerMultiNetExample_mem_eulerAdmissibleSet` and
   `eulerMultiNetCoupledExample_mem_eulerAdmissibleSet`.

## Main declarations

- `Papers.arxiv_2104_09625.oneWayWaveNet`, `Papers.arxiv_2104_09625.oneWayWaveNetExample`,
  `Papers.arxiv_2104_09625.isMinOn_diffLossDiscrete_oneWayWaveNetExample`
- `Papers.arxiv_2104_09625.eulerSingleNet`, `Papers.arxiv_2104_09625.eulerSingleNetExample`,
  `Papers.arxiv_2104_09625.eulerSingleNetExample_realizeAt_id`,
  `Papers.arxiv_2104_09625.eulerSingleNetExample_realizeAt_relu`,
  `Papers.arxiv_2104_09625.fdNetRollout_eulerSingleNetExample_id`,
  `Papers.arxiv_2104_09625.norm_fdNetRollout_eulerSingleNetExample_sub_le`
- `Papers.arxiv_2104_09625.idMatrixNet`, `Papers.arxiv_2104_09625.idMatrixNet_realizeAt`,
  `Papers.arxiv_2104_09625.fdNetRollout_idMatrixNet`,
  `Papers.arxiv_2104_09625.idReluNet`, `Papers.arxiv_2104_09625.idReluNet_realize`,
  `Papers.arxiv_2104_09625.fdNetRollout_idReluNet`
- `Papers.arxiv_2104_09625.EulerMultiNet`, `Papers.arxiv_2104_09625.EulerMultiNet.paramCount`,
  `Papers.arxiv_2104_09625.EulerMultiNet.realizePrim`,
  `Papers.arxiv_2104_09625.EulerMultiNet.continuous_realizePrim`,
  `Papers.arxiv_2104_09625.EulerMultiNet.realizeCons`,
  `Papers.arxiv_2104_09625.EulerMultiNet.realizePrimCoupled`,
  `Papers.arxiv_2104_09625.EulerMultiNet.realizeConsCoupled`,
  `Papers.arxiv_2104_09625.EulerMultiNet.eulerPressureOfCons_realizeCons`,
  `Papers.arxiv_2104_09625.EulerMultiNet.mem_eulerAdmissibleSet_realizeCons`,
  `Papers.arxiv_2104_09625.eulerMultiNetExample`,
  `Papers.arxiv_2104_09625.eulerMultiNetExample_mem_eulerAdmissibleSet`,
  `Papers.arxiv_2104_09625.eulerMultiNetCoupledExample`,
  `Papers.arxiv_2104_09625.eulerMultiNetCoupledExample_mem_eulerAdmissibleSet`

## Source correspondence

From `FD_Net_Final.tex` (`arXiv:2104.09625`, Sections 3.1–3.3):
- Section 3.1 (`3` fully-connected layers with `100` hidden units per layer): `oneWayWaveNet`,
  `oneWayWaveNetExample`, `isMinOn_diffLossDiscrete_oneWayWaveNetExample`.
- Section 3.2 (Initialization of parameters): `idMatrixNet`, `fdNetRollout_idMatrixNet`,
  `idReluNet`, `fdNetRollout_idReluNet`.
- Section 3.3 (Single-model `300 → 330 → 300` & multi-network `3 × [inDim, 1024, 100]`):
  `eulerSingleNet`, `eulerSingleNetExample`, `EulerMultiNet`, `eulerMultiNetExample`,
  `eulerMultiNetCoupledExample`.

## Formalization Notes

See `README.md#formalization-notes` Item 3 regarding the parameterized per-subnetwork input
dimension `inDim` of `EulerMultiNet` (Section 3.3).
-/

public section

namespace Papers.arxiv_2104_09625

open Set
open scoped BigOperators

/-! ### 1. One-Way Wave Network Architecture (Section 3.1) -/

section OneWayWaveArchitectures

/-- 3-layer fully-connected ReLU architecture of Section 3.1: input width `inDim`, two hidden
layers of width `100` each (total 3 affine layers: `inDim → 100 → 100 → outDim`), matching the
paper's `3` fully-connected layers with `100` hidden units per layer. -/
@[expose] def oneWayWaveNet {inDim outDim : ℕ}
    (L₁ : NeuralNetwork.AffineLayer inDim 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100)
    (L₃ : NeuralNetwork.AffineLayer 100 outDim) : NeuralNetwork.ANN :=
  ⟨inDim, outDim,
    NeuralNetwork.ANNChain.cons L₁
      (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩

@[simp, grind =]
lemma inDim_oneWayWaveNet {inDim outDim : ℕ}
    (L₁ : NeuralNetwork.AffineLayer inDim 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100)
    (L₃ : NeuralNetwork.AffineLayer 100 outDim) :
    (oneWayWaveNet L₁ L₂ L₃).inDim = inDim := rfl

@[simp, grind =]
lemma outDim_oneWayWaveNet {inDim outDim : ℕ}
    (L₁ : NeuralNetwork.AffineLayer inDim 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100)
    (L₃ : NeuralNetwork.AffineLayer 100 outDim) :
    (oneWayWaveNet L₁ L₂ L₃).outDim = outDim := rfl

@[simp, grind =]
lemma dims_oneWayWaveNet {inDim outDim : ℕ}
    (L₁ : NeuralNetwork.AffineLayer inDim 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100)
    (L₃ : NeuralNetwork.AffineLayer 100 outDim) :
    (oneWayWaveNet L₁ L₂ L₃).dims = [inDim, 100, 100, outDim] := rfl

@[simp, grind =]
lemma hiddenDim_oneWayWaveNet {inDim outDim : ℕ}
    (L₁ : NeuralNetwork.AffineLayer inDim 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100)
    (L₃ : NeuralNetwork.AffineLayer 100 outDim) :
    (oneWayWaveNet L₁ L₂ L₃).hiddenDim = [100, 100] := rfl

/-- Non-degenerate 3-layer ReLU `oneWayWaveNet` on the Section 3.1 `dx = 0.01` grid (`101` nodes
on `[0, 1]`): widths `[101, 100, 100, 101]`. -/
@[expose] def oneWayWaveNetExample : NeuralNetwork.ANN :=
  oneWayWaveNet (inDim := 101) (outDim := 101)
    ⟨Matrix.of fun (i : Fin 100) (j : Fin 101) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩
    ⟨(1 : Matrix (Fin 100) (Fin 100) ℝ), 0⟩
    ⟨Matrix.of fun (i : Fin 101) (j : Fin 100) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩

lemma oneWayWaveNetExample_def :
    oneWayWaveNetExample =
      oneWayWaveNet (inDim := 101) (outDim := 101)
        ⟨Matrix.of fun (i : Fin 100) (j : Fin 101) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩
        ⟨(1 : Matrix (Fin 100) (Fin 100) ℝ), 0⟩
        ⟨Matrix.of fun (i : Fin 101) (j : Fin 100) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩ :=
  rfl

@[simp, grind =]
lemma dims_oneWayWaveNetExample : oneWayWaveNetExample.dims = [101, 100, 100, 101] := rfl

@[simp, grind =]
lemma inDim_oneWayWaveNetExample : oneWayWaveNetExample.inDim = 101 := rfl

@[simp, grind =]
lemma outDim_oneWayWaveNetExample : oneWayWaveNetExample.outDim = 101 := rfl

lemma oneWayWaveNetExample_realizeAt (a : ℝ → ℝ) (x : Fin 101 → ℝ) (i : Fin 101) :
    oneWayWaveNetExample.realizeAt a inDim_oneWayWaveNetExample outDim_oneWayWaveNetExample x i =
      if (i : ℕ) < 100 then
        ∑ j : Fin 100, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
          a (∑ k : Fin 100, (1 : Matrix (Fin 100) (Fin 100) ℝ) j k *
            a (∑ l : Fin 101, (if (k : ℕ) = (l : ℕ) then (1 : ℝ) else 0) * x l))
      else 0 := by
  change (∑ j : Fin 100, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
      a ((∑ k : Fin 100, (1 : Matrix (Fin 100) (Fin 100) ℝ) j k *
        a ((∑ l : Fin 101, (if (k : ℕ) = (l : ℕ) then (1 : ℝ) else 0) * x l) + 0)) + 0)) + 0 = _
  simp only [add_zero]
  split_ifs with hi
  · rfl
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := j.2
    have hne : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [hne]

/-- On the zero initial profile `oneWayWaveIC` with zero boundary datum, `oneWayWaveNetExample`
under `NeuralNetwork.relu` evaluates to `0` at every spatial grid node and attains global
optimality (`0`) of `diffLossDiscrete`. -/
theorem isMinOn_diffLossDiscrete_oneWayWaveNetExample
    (pts_p : Fin 99 → ℝ) (pts_b : Fin 1 → ℝ) :
    let uZero : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (fun _ ↦
        if x ∈ Set.Icc (0 : ℝ) 1 then
          oneWayWaveNetExample.realizeAt NeuralNetwork.relu
            inDim_oneWayWaveNetExample outDim_oneWayWaveNetExample (fun _ ↦ 0) ⟨0, by decide⟩
        else 0)
    IsMinOn (diffLossDiscrete oneWayWaveFlux 0.01 0.01 uZero uZero pts_p pts_b)
      Set.univ uZero := by
  intro uZero
  have hzero_pt :
      oneWayWaveNetExample.realizeAt NeuralNetwork.relu
        inDim_oneWayWaveNetExample outDim_oneWayWaveNetExample (fun _ ↦ 0) ⟨0, by decide⟩ = 0 := by
    rw [oneWayWaveNetExample_realizeAt]
    simp [NeuralNetwork.relu_zero]
  have hval : ∀ x : ℝ, uZero x = 0 := by
    intro x
    ext i
    rw [Fin.eq_zero i]
    dsimp [uZero]
    change (if x ∈ Set.Icc (0 : ℝ) 1 then
        oneWayWaveNetExample.realizeAt NeuralNetwork.relu
          inDim_oneWayWaveNetExample outDim_oneWayWaveNetExample (fun _ ↦ 0) ⟨0, by decide⟩
      else 0) = 0
    rw [hzero_pt, ite_self]
  refine isMinOn_diffLossDiscrete_of_exact oneWayWaveFlux 0.01 0.01 uZero uZero pts_p pts_b
    (fun i ↦ ?_) (fun j ↦ ?_)
  · simp [diffResidual_apply, forwardTimeDiff_apply, backwardSpaceDiff_apply, hval]
  · simp [hval]

end OneWayWaveArchitectures

/-! ### 2. Identity Initialization and Euler Architectures (Sections 3.2–3.3) -/

section EulerArchitectures

/-- Network architecture for Section 3.3 single-model Euler experiment (`100` spatial points,
`3` conservative quantities flattened to `300`, `1` hidden layer of width `330`, output `300`). -/
@[expose] def eulerSingleNet
    (L₁ : NeuralNetwork.AffineLayer 300 330)
    (L₂ : NeuralNetwork.AffineLayer 330 300) : NeuralNetwork.ANN :=
  ⟨300, 300, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

@[simp, grind =]
lemma inDim_eulerSingleNet
    (L₁ : NeuralNetwork.AffineLayer 300 330)
    (L₂ : NeuralNetwork.AffineLayer 330 300) :
    (eulerSingleNet L₁ L₂).inDim = 300 := rfl

@[simp, grind =]
lemma outDim_eulerSingleNet
    (L₁ : NeuralNetwork.AffineLayer 300 330)
    (L₂ : NeuralNetwork.AffineLayer 330 300) :
    (eulerSingleNet L₁ L₂).outDim = 300 := rfl

@[simp, grind =]
lemma dims_eulerSingleNet
    (L₁ : NeuralNetwork.AffineLayer 300 330)
    (L₂ : NeuralNetwork.AffineLayer 330 300) :
    (eulerSingleNet L₁ L₂).dims = [300, 330, 300] := rfl

/-- Non-degenerate instantiation of `eulerSingleNet` whose weight matrices restrict to the
truncated identity (`1` on matching indices): under the linear activation `id`, it realizes the
exact identity on `ℝ³⁰⁰`, whereas under `NeuralNetwork.relu`, it acts coordinatewise as
`NeuralNetwork.relu` (fixing nonnegative vectors such as density/energy and zeroing negative
entries). -/
@[expose] def eulerSingleNetExample : NeuralNetwork.ANN :=
  eulerSingleNet
    ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩
    ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩

lemma eulerSingleNetExample_def :
    eulerSingleNetExample =
      eulerSingleNet
        ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩
        ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩ := rfl

@[simp, grind =]
lemma dims_eulerSingleNetExample : eulerSingleNetExample.dims = [300, 330, 300] := rfl

@[simp, grind =]
lemma inDim_eulerSingleNetExample : eulerSingleNetExample.inDim = 300 := rfl

@[simp, grind =]
lemma outDim_eulerSingleNetExample : eulerSingleNetExample.outDim = 300 := rfl

private lemma eulerSingleNetExample_realizeAt_aux (a : ℝ → ℝ) (x : Fin 300 → ℝ) :
    eulerSingleNetExample.realizeAt a
      inDim_eulerSingleNetExample outDim_eulerSingleNetExample x = fun i ↦ a (x i) := by
  ext i
  change (∑ j : Fin 330, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
      a ((∑ k : Fin 300, (if (j : ℕ) = (k : ℕ) then (1 : ℝ) else 0) * x k) + 0)) + 0 = a (x i)
  have hi : (i : ℕ) < 330 := lt_trans i.2 (by omega)
  let j₀ : Fin 330 := ⟨i.1, hi⟩
  have houter : (∑ j : Fin 330, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
      a ((∑ k : Fin 300, (if (j : ℕ) = (k : ℕ) then (1 : ℝ) else 0) * x k) + 0)) =
      a ((∑ k : Fin 300, (if (j₀ : ℕ) = (k : ℕ) then (1 : ℝ) else 0) * x k) + 0) := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [houter, add_zero]
  have hinner : (∑ k : Fin 300, (if (j₀ : ℕ) = (k : ℕ) then (1 : ℝ) else 0) * x k) = x i := by
    rw [Finset.sum_eq_single i]
    · simp [j₀]
    · intro k _ hk
      have hne : (j₀ : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext (show (k : ℕ) = (i : ℕ) from h.symm))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hinner, add_zero]

@[simp, grind =]
theorem eulerSingleNetExample_realizeAt_id (x : Fin 300 → ℝ) :
    eulerSingleNetExample.realizeAt id
      inDim_eulerSingleNetExample outDim_eulerSingleNetExample x = x :=
  eulerSingleNetExample_realizeAt_aux id x

@[simp, grind =]
theorem eulerSingleNetExample_realizeAt_relu (x : Fin 300 → ℝ) :
    eulerSingleNetExample.realizeAt NeuralNetwork.relu
        inDim_eulerSingleNetExample outDim_eulerSingleNetExample x =
      fun i ↦ NeuralNetwork.relu (x i) :=
  eulerSingleNetExample_realizeAt_aux NeuralNetwork.relu x

/-- Exact identity rollout on flattened `100 × 3` Euler states: under linear activation `id`,
iterating `unflattenSeq ∘ eulerSingleNetExample.realizeAt id ... ∘ flattenSeq` fixes every grid
state `U : Fin 100 → Fin 3 → ℝ`. -/
theorem fdNetRollout_eulerSingleNetExample_id (U : Fin 100 → Fin 3 → ℝ) (k : ℕ) :
    fdNetRollout
      (fun _ V ↦ unflattenSeq (eulerSingleNetExample.realizeAt id
        inDim_eulerSingleNetExample outDim_eulerSingleNetExample (flattenSeq V))) U k = U := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [fdNetRollout_succ, ih, eulerSingleNetExample_realizeAt_id, unflattenSeq_flattenSeq]

/-- Flattened `Euler` conservative-state step error bound: applying `fdNetRollout` to
`eulerSingleNetExample` under `NeuralNetwork.relu` on flattened `100 × 3` Euler grid vectors
`EuclideanSpace ℝ (Fin 300)` obeys `norm_fdNetRollout_sub_le` with Lipschitz constant `1`. -/
theorem norm_fdNetRollout_eulerSingleNetExample_sub_le
    (uExact : ℕ → EuclideanSpace ℝ (Fin 300)) {ε : ℝ}
    (htrunc : ∀ k, ‖WithLp.toLp 2 (eulerSingleNetExample.realizeAt NeuralNetwork.relu
      inDim_eulerSingleNetExample outDim_eulerSingleNetExample (uExact k).ofLp) -
        uExact (k + 1)‖ ≤ ε)
    (u₀ : EuclideanSpace ℝ (Fin 300)) (k : ℕ) :
    ‖fdNetRollout (fun _ v ↦ WithLp.toLp 2 (eulerSingleNetExample.realizeAt NeuralNetwork.relu
        inDim_eulerSingleNetExample outDim_eulerSingleNetExample v.ofLp)) u₀ k - uExact k‖ ≤
      1 ^ k * ‖u₀ - uExact 0‖ + ε * ∑ j ∈ Finset.range k, (1 : ℝ) ^ j := by
  let step : ℕ → EuclideanSpace ℝ (Fin 300) → EuclideanSpace ℝ (Fin 300) :=
    fun _ v ↦ WithLp.toLp 2 (eulerSingleNetExample.realizeAt NeuralNetwork.relu
      inDim_eulerSingleNetExample outDim_eulerSingleNetExample v.ofLp)
  have hlip : ∀ n (x y : EuclideanSpace ℝ (Fin 300)), ‖step n x - step n y‖ ≤ 1 * ‖x - y‖ := by
    intro _ x y
    rw [one_mul]
    dsimp only [step]
    rw [eulerSingleNetExample_realizeAt_relu, eulerSingleNetExample_realizeAt_relu,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 : |NeuralNetwork.relu (x.ofLp i) - NeuralNetwork.relu (y.ofLp i)| ≤
        |x.ofLp i - y.ofLp i| := by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        NeuralNetwork.lipschitzWith_relu.dist_le_mul (x.ofLp i) (y.ofLp i)
    have hsq : |NeuralNetwork.relu (x.ofLp i) - NeuralNetwork.relu (y.ofLp i)| ^ 2 ≤
        |x.ofLp i - y.ofLp i| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply]
    exact hsq
  exact norm_fdNetRollout_sub_le step u₀ uExact zero_le_one hlip htrunc k

/-- Identity-initialized single-layer linear network on `ℝ^d` (Section 3.2: identity matrix
initialization). -/
@[expose] def idMatrixNet (d : ℕ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.matrixANN (1 : Matrix (Fin d) (Fin d) ℝ)

lemma idMatrixNet_def (d : ℕ) :
    idMatrixNet d = NeuralNetwork.ANN.matrixANN (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
lemma inDim_idMatrixNet (d : ℕ) : (idMatrixNet d).inDim = d := rfl

@[simp, grind =]
lemma outDim_idMatrixNet (d : ℕ) : (idMatrixNet d).outDim = d := rfl

@[simp, grind =]
theorem idMatrixNet_realizeAt (d : ℕ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (idMatrixNet d).realizeAt a (inDim_idMatrixNet d) (outDim_idMatrixNet d) x = x := by
  change (idMatrixNet d).realize a x = x
  simp [idMatrixNet]

/-- Iterating `idMatrixNet d` preserves any initial vector `x : Fin d → ℝ` across all `k`
steps of `fdNetRollout`. -/
theorem fdNetRollout_idMatrixNet (d : ℕ) (a : ℝ → ℝ) (x : Fin d → ℝ) (k : ℕ) :
    fdNetRollout (fun _ v ↦
      (idMatrixNet d).realizeAt a (inDim_idMatrixNet d) (outDim_idMatrixNet d) v) x k = x := by
  induction k with
  | zero => rfl
  | succ m ih => rw [fdNetRollout_succ, ih, idMatrixNet_realizeAt]

/-- Multi-network architecture of Section 3.3 (`3` independent networks with
`inDim → 1024 → 100`) computing density, velocity, and pressure across a `100`-point spatial grid.
Parameterizing `inDim` covers both uncoupled per-field inputs (`inDim = 100`) and coupled
flattened three-field inputs (`inDim = 300`). -/
@[ext]
structure EulerMultiNet (inDim : ℕ) where
  /-- Density network `inDim → 1024 → 100`. -/
  densityNet : NeuralNetwork.ANN
  /-- Velocity network `inDim → 1024 → 100`. -/
  velocityNet : NeuralNetwork.ANN
  /-- Pressure network `inDim → 1024 → 100`. -/
  pressureNet : NeuralNetwork.ANN
  /-- Dimension tuple `[inDim, 1024, 100]` for density network. -/
  hdensity : densityNet.dims = [inDim, 1024, 100]
  /-- Dimension tuple `[inDim, 1024, 100]` for velocity network. -/
  hvelocity : velocityNet.dims = [inDim, 1024, 100]
  /-- Dimension tuple `[inDim, 1024, 100]` for pressure network. -/
  hpressure : pressureNet.dims = [inDim, 1024, 100]

namespace EulerMultiNet

private lemma inDim_eq_of_dims {inDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : Φ.dims = [inDim, 1024, 100]) : Φ.inDim = inDim := by
  rw [← Φ.dimAt_zero, Φ.dimAt_def 0, h]
  rfl

private lemma outDim_eq_100_of_dims {inDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : Φ.dims = [inDim, 1024, 100]) : Φ.outDim = 100 := by
  have hlen : Φ.length = 2 := by
    have hs := congrArg List.length h
    rw [Φ.length_dims] at hs
    simp only [List.length_cons, List.length_nil] at hs
    omega
  rw [← Φ.dimAt_length, hlen, Φ.dimAt_def 2, h]
  rfl

private lemma paramCount_eq_of_dims {inDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : Φ.dims = [inDim, 1024, 100]) :
    Φ.paramCount = 1024 * (inDim + 1) + 100 * 1025 := by
  have hlen : Φ.length = 2 := by
    have hs := congrArg List.length h
    rw [Φ.length_dims] at hs
    simp only [List.length_cons, List.length_nil] at hs
    omega
  have hd0 : Φ.dimAt 0 = inDim := by rw [Φ.dimAt_def, h]; rfl
  have hd1 : Φ.dimAt 1 = 1024 := by rw [Φ.dimAt_def, h]; rfl
  have hd2 : Φ.dimAt 2 = 100 := by rw [Φ.dimAt_def, h]; rfl
  rw [Φ.paramCount_eq_sum_dimAt, hlen, Finset.sum_range_succ, Finset.sum_range_one,
    hd0, hd1, hd2]

/-- Input dimension of the density subnetwork (`inDim`). -/
@[simp, grind =]
lemma inDim_densityNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.densityNet.inDim = inDim :=
  inDim_eq_of_dims N.hdensity

/-- Output dimension of the density subnetwork (`100`). -/
@[simp, grind =]
lemma outDim_densityNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.densityNet.outDim = 100 :=
  outDim_eq_100_of_dims N.hdensity

/-- Input dimension of the velocity subnetwork (`inDim`). -/
@[simp, grind =]
lemma inDim_velocityNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.velocityNet.inDim = inDim :=
  inDim_eq_of_dims N.hvelocity

/-- Output dimension of the velocity subnetwork (`100`). -/
@[simp, grind =]
lemma outDim_velocityNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.velocityNet.outDim = 100 :=
  outDim_eq_100_of_dims N.hvelocity

/-- Input dimension of the pressure subnetwork (`inDim`). -/
@[simp, grind =]
lemma inDim_pressureNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.pressureNet.inDim = inDim :=
  inDim_eq_of_dims N.hpressure

/-- Output dimension of the pressure subnetwork (`100`). -/
@[simp, grind =]
lemma outDim_pressureNet {inDim : ℕ} (N : EulerMultiNet inDim) : N.pressureNet.outDim = 100 :=
  outDim_eq_100_of_dims N.hpressure

/-- Exact total trainable scalar parameter count across the three `[inDim, 1024, 100]`
subnetworks (`3 * (1024 * (inDim + 1) + 100 * 1025)`). -/
@[expose] def paramCount {inDim : ℕ} (N : EulerMultiNet inDim) : ℕ :=
  N.densityNet.paramCount + N.velocityNet.paramCount + N.pressureNet.paramCount

@[simp, grind =]
theorem paramCount_eq {inDim : ℕ} (N : EulerMultiNet inDim) :
    N.paramCount = 3 * (1024 * (inDim + 1) + 100 * 1025) := by
  dsimp only [paramCount]
  rw [paramCount_eq_of_dims N.hdensity, paramCount_eq_of_dims N.hvelocity,
    paramCount_eq_of_dims N.hpressure]
  ring

/-- Total scalar parameter count in the uncoupled `inDim = 100` configuration (`617772`). -/
theorem paramCount_eq_100 (N : EulerMultiNet 100) : N.paramCount = 617772 := by
  rw [N.paramCount_eq]

/-- Total scalar parameter count in the coupled `inDim = 300` configuration (`1232172`). -/
theorem paramCount_eq_300 (N : EulerMultiNet 300) : N.paramCount = 1232172 := by
  rw [N.paramCount_eq]

/-- Forward primitive prediction `(ρ, u, p)` on the `100`-point spatial grid produced by the
three independent networks from `inDim`-dimensional inputs `(xρ, xu, xp)`. -/
@[expose] def realizePrim {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) :
    (Fin 100 → ℝ) × (Fin 100 → ℝ) × (Fin 100 → ℝ) :=
  (N.densityNet.realizeAt a N.inDim_densityNet N.outDim_densityNet xρ,
    N.velocityNet.realizeAt a N.inDim_velocityNet N.outDim_velocityNet xu,
    N.pressureNet.realizeAt a N.inDim_pressureNet N.outDim_pressureNet xp)

/-- Definitional unfolding of `EulerMultiNet.realizePrim`. -/
lemma realizePrim_def {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) :
    N.realizePrim a xρ xu xp =
      (N.densityNet.realizeAt a N.inDim_densityNet N.outDim_densityNet xρ,
        N.velocityNet.realizeAt a N.inDim_velocityNet N.outDim_velocityNet xu,
        N.pressureNet.realizeAt a N.inDim_pressureNet N.outDim_pressureNet xp) := rfl

/-- Continuity of `EulerMultiNet.realizePrim` on the product state space
`(Fin inDim → ℝ) × (Fin inDim → ℝ) × (Fin inDim → ℝ)` for every continuous activation `a`. -/
theorem continuous_realizePrim {inDim : ℕ} (N : EulerMultiNet inDim) {a : ℝ → ℝ}
    (ha : Continuous a) :
    Continuous fun state : (Fin inDim → ℝ) × (Fin inDim → ℝ) × (Fin inDim → ℝ) ↦
      N.realizePrim a state.1 state.2.1 state.2.2 := by
  refine (N.densityNet.continuous_realizeAt ha N.inDim_densityNet N.outDim_densityNet |>.comp
      continuous_fst).prodMk ?_
  exact (N.velocityNet.continuous_realizeAt ha N.inDim_velocityNet N.outDim_velocityNet |>.comp
      (continuous_fst.comp continuous_snd)).prodMk
    (N.pressureNet.continuous_realizeAt ha N.inDim_pressureNet N.outDim_pressureNet |>.comp
      (continuous_snd.comp continuous_snd))

/-- Conservative-variable grid prediction combining the three primitive outputs `(ρ, u, p)` via
`eulerStateFromPrim ρ u (p / ρ)` (`E = (1 / 2) * ρ * u^2 + p`, Eq. (13)–(14)). Meaningful when
predicted density satisfies `ρ ≠ 0` at each grid point (see
`mem_eulerAdmissibleSet_realizeCons` and `eulerPressureOfCons_realizeCons`). -/
@[expose] noncomputable def realizeCons {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) : Fin 100 → EuclideanSpace ℝ (Fin 3) :=
  let prim := N.realizePrim a xρ xu xp
  fun j ↦ eulerStateFromPrim (prim.1 j) (prim.2.1 j) (prim.2.2 j / prim.1 j)

lemma realizeCons_def {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) :
    N.realizeCons a xρ xu xp =
      let prim := N.realizePrim a xρ xu xp
      fun j ↦ eulerStateFromPrim (prim.1 j) (prim.2.1 j) (prim.2.2 j / prim.1 j) := rfl

@[simp, grind =]
lemma realizeCons_apply {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) (j : Fin 100) :
    N.realizeCons a xρ xu xp j =
      let prim := N.realizePrim a xρ xu xp
      eulerStateFromPrim (prim.1 j) (prim.2.1 j) (prim.2.2 j / prim.1 j) := rfl

/-- Exact equation-of-state recovery on `EulerMultiNet.realizeCons`: whenever the predicted
density at grid node `j` is nonzero (`prim.1 j ≠ 0`), `CompressibleEuler.eulerPressureOfCons 2`
recovers the predicted pressure `prim.2.2 j`. -/
theorem eulerPressureOfCons_realizeCons {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) (j : Fin 100)
    (hρ : (N.realizePrim a xρ xu xp).1 j ≠ 0) :
    CompressibleEuler.eulerPressureOfCons 2
        (eulerVecToCons (N.realizeCons a xρ xu xp j)) =
      (N.realizePrim a xρ xu xp).2.2 j := by
  rw [N.realizeCons_apply, eulerPressureOfCons_eulerStateFromPrim hρ, eulerPressure_apply,
    mul_div_cancel₀ _ hρ]

/-- Admissibility of `EulerMultiNet.realizeCons`: whenever predicted density and pressure at
grid node `j` are strictly positive (`0 < ρ_j`, `0 < p_j`), the conservative state lies in
`CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem mem_eulerAdmissibleSet_realizeCons {inDim : ℕ} (N : EulerMultiNet inDim) (a : ℝ → ℝ)
    (xρ xu xp : Fin inDim → ℝ) (j : Fin 100)
    (hρ : 0 < (N.realizePrim a xρ xu xp).1 j)
    (hp : 0 < (N.realizePrim a xρ xu xp).2.2 j) :
    eulerVecToCons (N.realizeCons a xρ xu xp j) ∈
      CompressibleEuler.eulerAdmissibleSet 1 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
  set prim := N.realizePrim a xρ xu xp
  have hnorm : ‖(eulerVecToCons (N.realizeCons a xρ xu xp j)).2.1‖ ^ 2 =
      (prim.1 j * prim.2.1 j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [prim]
  refine ⟨hρ, ?_⟩
  change 0 < (N.realizeCons a xρ xu xp j 2) -
      ‖(eulerVecToCons (N.realizeCons a xρ xu xp j)).2.1‖ ^ 2 / (2 * prim.1 j)
  rw [hnorm, realizeCons_apply, eulerStateFromPrim_two, mul_div_cancel₀ _ hρ.ne']
  have hkin : (1 / 2 : ℝ) * prim.1 j * prim.2.1 j ^ 2 -
      (prim.1 j * prim.2.1 j) ^ 2 / (2 * prim.1 j) = 0 := by
    field_simp [hρ.ne']
    ring
  linarith

/-- Coupled `300`-input forward primitive prediction `(ρ, u, p)`: all three `300 → 1024 → 100`
subnetworks receive the full flattened `100 × 3` state `flattenSeq state`. -/
@[expose] def realizePrimCoupled (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) :
    (Fin 100 → ℝ) × (Fin 100 → ℝ) × (Fin 100 → ℝ) :=
  let flat := flattenSeq state
  N.realizePrim a flat flat flat

/-- Definitional unfolding of `EulerMultiNet.realizePrimCoupled`. -/
lemma realizePrimCoupled_def (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) :
    N.realizePrimCoupled a state =
      N.realizePrim a (flattenSeq state) (flattenSeq state) (flattenSeq state) := rfl

/-- Continuity of `EulerMultiNet.realizePrimCoupled` on `Fin 100 → Fin 3 → ℝ` for every
continuous activation `a : ℝ → ℝ`. -/
theorem continuous_realizePrimCoupled (N : EulerMultiNet 300) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous fun state : Fin 100 → Fin 3 → ℝ ↦ N.realizePrimCoupled a state := by
  have hflat : Continuous (flattenSeq : (Fin 100 → Fin 3 → ℝ) → (Fin 300 → ℝ)) :=
    continuous_pi fun idx ↦ (continuous_apply _).comp (continuous_apply _)
  exact (N.continuous_realizePrim ha).comp (hflat.prodMk (hflat.prodMk hflat))

/-- Coupled `300`-input conservative-variable prediction on `Fin 100 → Fin 3 → ℝ`. -/
@[expose] noncomputable def realizeConsCoupled (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) : Fin 100 → EuclideanSpace ℝ (Fin 3) :=
  let flat := flattenSeq state
  N.realizeCons a flat flat flat

lemma realizeConsCoupled_def (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) :
    N.realizeConsCoupled a state =
      N.realizeCons a (flattenSeq state) (flattenSeq state) (flattenSeq state) := rfl

/-- Exact equation-of-state recovery on `EulerMultiNet.realizeConsCoupled`. -/
theorem eulerPressureOfCons_realizeConsCoupled (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) (j : Fin 100)
    (hρ : (N.realizePrimCoupled a state).1 j ≠ 0) :
    CompressibleEuler.eulerPressureOfCons 2
        (eulerVecToCons (N.realizeConsCoupled a state j)) =
      (N.realizePrimCoupled a state).2.2 j :=
  N.eulerPressureOfCons_realizeCons a (flattenSeq state) (flattenSeq state) (flattenSeq state) j hρ

/-- Admissibility of `EulerMultiNet.realizeConsCoupled` whenever predicted density and pressure
at grid node `j` are strictly positive. -/
theorem mem_eulerAdmissibleSet_realizeConsCoupled (N : EulerMultiNet 300) (a : ℝ → ℝ)
    (state : Fin 100 → Fin 3 → ℝ) (j : Fin 100)
    (hρ : 0 < (N.realizePrimCoupled a state).1 j)
    (hp : 0 < (N.realizePrimCoupled a state).2.2 j) :
    eulerVecToCons (N.realizeConsCoupled a state j) ∈
      CompressibleEuler.eulerAdmissibleSet 1 :=
  N.mem_eulerAdmissibleSet_realizeCons a (flattenSeq state) (flattenSeq state) (flattenSeq state)
    j hρ hp

end EulerMultiNet

/-- Construct a `100 → 1024 → 100` ReLU identity network embedding `idRelu 100` (using the first
`200` hidden units for `x ↦ (x, -x)` and zero-padding the remaining `824` hidden units with
optional distinct bias `c` on the unused channels, which are multiplied by `0` in the output
layer). Under `NeuralNetwork.relu`, every such network realizes the exact identity on `ℝ¹⁰⁰`. -/
@[expose] def eulerIdentitySubNet (c : ℝ) : NeuralNetwork.ANN :=
  ⟨100, 100,
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun (i : Fin 1024) (j : Fin 100) ↦
          if (i : ℕ) = 2 * (j : ℕ) then 1
          else if (i : ℕ) = 2 * (j : ℕ) + 1 then -1
          else 0,
        fun i ↦ if (i : ℕ) < 200 then 0 else c⟩
      (NeuralNetwork.ANNChain.single
        ⟨Matrix.of fun (i : Fin 100) (j : Fin 1024) ↦
            if (j : ℕ) = 2 * (i : ℕ) then 1
            else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1
            else 0,
          0⟩)⟩

lemma eulerIdentitySubNet_def (c : ℝ) :
    eulerIdentitySubNet c =
      ⟨100, 100,
        NeuralNetwork.ANNChain.cons
          ⟨Matrix.of fun (i : Fin 1024) (j : Fin 100) ↦
              if (i : ℕ) = 2 * (j : ℕ) then 1
              else if (i : ℕ) = 2 * (j : ℕ) + 1 then -1
              else 0,
            fun i ↦ if (i : ℕ) < 200 then 0 else c⟩
          (NeuralNetwork.ANNChain.single
            ⟨Matrix.of fun (i : Fin 100) (j : Fin 1024) ↦
                if (j : ℕ) = 2 * (i : ℕ) then 1
                else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1
                else 0,
              0⟩)⟩ := rfl

@[simp, grind =]
lemma dims_eulerIdentitySubNet (c : ℝ) : (eulerIdentitySubNet c).dims = [100, 1024, 100] := rfl

@[simp, grind =]
lemma inDim_eulerIdentitySubNet (c : ℝ) : (eulerIdentitySubNet c).inDim = 100 := rfl

@[simp, grind =]
lemma outDim_eulerIdentitySubNet (c : ℝ) : (eulerIdentitySubNet c).outDim = 100 := rfl

@[simp, grind =]
theorem eulerIdentitySubNet_realizeAt_relu (c : ℝ) (x : Fin 100 → ℝ) :
    (eulerIdentitySubNet c).realizeAt NeuralNetwork.relu
      (inDim_eulerIdentitySubNet c) (outDim_eulerIdentitySubNet c) x = x := by
  ext i
  change (∑ j : Fin 1024,
      (if (j : ℕ) = 2 * (i : ℕ) then (1 : ℝ)
        else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1 else 0) *
      NeuralNetwork.relu
        ((∑ k : Fin 100,
            (if (j : ℕ) = 2 * (k : ℕ) then (1 : ℝ)
              else if (j : ℕ) = 2 * (k : ℕ) + 1 then -1 else 0) * x k) +
          (if (j : ℕ) < 200 then 0 else c))) + 0 = x i
  rw [add_zero]
  let j₀ : Fin 1024 := ⟨2 * i.1, by omega⟩
  let j₁ : Fin 1024 := ⟨2 * i.1 + 1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  let f : Fin 1024 → ℝ := fun j ↦
    (if (j : ℕ) = 2 * (i : ℕ) then (1 : ℝ)
      else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1 else 0) *
    NeuralNetwork.relu
      ((∑ k : Fin 100,
          (if (j : ℕ) = 2 * (k : ℕ) then (1 : ℝ)
            else if (j : ℕ) = 2 * (k : ℕ) + 1 then -1 else 0) * x k) +
        (if (j : ℕ) < 200 then 0 else c))
  have hsplit : ∑ j : Fin 1024, f j = f j₀ + f j₁ := by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase j₀) f
      (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩)
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hne0 : (j : ℕ) ≠ 2 * (i : ℕ) := fun h ↦ hj0 (Fin.ext h)
      have hne1 : (j : ℕ) ≠ 2 * (i : ℕ) + 1 := fun h ↦ hj1 (Fin.ext h)
      simp [f, hne0, hne1]
    rw [hrest, add_zero] at h2
    rw [← h1, ← h2]
  have hinner0 : (∑ k : Fin 100,
      (if (j₀ : ℕ) = 2 * (k : ℕ) then (1 : ℝ)
        else if (j₀ : ℕ) = 2 * (k : ℕ) + 1 then -1 else 0) * x k) = x i := by
    rw [Finset.sum_eq_single i]
    · simp [j₀]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
      have hne0 : (j₀ : ℕ) ≠ 2 * (k : ℕ) := by simp [j₀]; omega
      have hne1 : (j₀ : ℕ) ≠ 2 * (k : ℕ) + 1 := by simp [j₀]; omega
      simp [hne0, hne1]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hinner1 : (∑ k : Fin 100,
      (if (j₁ : ℕ) = 2 * (k : ℕ) then (1 : ℝ)
        else if (j₁ : ℕ) = 2 * (k : ℕ) + 1 then -1 else 0) * x k) = -x i := by
    rw [Finset.sum_eq_single i]
    · have hne0 : (j₁ : ℕ) ≠ 2 * (i : ℕ) := by simp [j₁]
      simp [j₁]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
      have hne0 : (j₁ : ℕ) ≠ 2 * (k : ℕ) := by simp [j₁]; omega
      have hne1 : (j₁ : ℕ) ≠ 2 * (k : ℕ) + 1 := by simp [j₁]; omega
      simp [hne0, hne1]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hf₀ : f j₀ = NeuralNetwork.relu (x i) := by
    have hj₀_lt : 2 * (i : ℕ) < 200 := by omega
    have hj₀_eq : (j₀ : ℕ) = 2 * (i : ℕ) := rfl
    dsimp only [f]
    rw [hinner0, hj₀_eq]
    simp [hj₀_lt]
  have hf₁ : f j₁ = -NeuralNetwork.relu (-x i) := by
    have hj₁_lt : 2 * (i : ℕ) + 1 < 200 := by omega
    have hj₁_eq : (j₁ : ℕ) = 2 * (i : ℕ) + 1 := rfl
    dsimp only [f]
    rw [hinner1, hj₁_eq]
    simp [hj₁_lt]
  change ∑ j : Fin 1024, f j = x i
  rw [hsplit, hf₀, hf₁, ← sub_eq_add_neg, NeuralNetwork.relu_sub_relu_neg]

/-- Non-degenerate instantiation of `EulerMultiNet 100` with three distinct `100 → 1024 → 100`
ReLU networks embedding `NeuralNetwork.ANN.idRelu 100`: under `NeuralNetwork.relu`, it acts as
the exact identity on arbitrary `(ρ, u, p) ∈ (Fin 100 → ℝ)³` (including negative velocities
`u < 0`). -/
@[expose] def eulerMultiNetExample : EulerMultiNet 100 :=
  ⟨eulerIdentitySubNet 1, eulerIdentitySubNet 2, eulerIdentitySubNet 3, rfl, rfl, rfl⟩

@[simp, grind =]
theorem eulerMultiNetExample_realizePrim_relu (ρPrev uPrev pPrev : Fin 100 → ℝ) :
    eulerMultiNetExample.realizePrim NeuralNetwork.relu ρPrev uPrev pPrev =
      (ρPrev, uPrev, pPrev) := by
  simp only [EulerMultiNet.realizePrim_def, eulerMultiNetExample]
  exact Prod.ext (eulerIdentitySubNet_realizeAt_relu 1 ρPrev)
    (Prod.ext (eulerIdentitySubNet_realizeAt_relu 2 uPrev)
      (eulerIdentitySubNet_realizeAt_relu 3 pPrev))

/-- On strictly positive initial density and pressure profiles (`0 < ρPrev j`, `0 < pPrev j`)
with arbitrary velocities (even negative), `eulerMultiNetExample.realizeCons NeuralNetwork.relu`
produces strictly admissible conservative states across all `100` spatial grid points. -/
theorem eulerMultiNetExample_mem_eulerAdmissibleSet (ρPrev uPrev pPrev : Fin 100 → ℝ)
    (hρ : ∀ j, 0 < ρPrev j) (hp : ∀ j, 0 < pPrev j) (j : Fin 100) :
    eulerVecToCons (eulerMultiNetExample.realizeCons NeuralNetwork.relu ρPrev uPrev pPrev j) ∈
      CompressibleEuler.eulerAdmissibleSet 1 := by
  refine eulerMultiNetExample.mem_eulerAdmissibleSet_realizeCons NeuralNetwork.relu
    ρPrev uPrev pPrev j ?_ ?_
  · rw [eulerMultiNetExample_realizePrim_relu]; exact hρ j
  · rw [eulerMultiNetExample_realizePrim_relu]; exact hp j

/-- Construct a `300 → 1024 → 100` ReLU network extracting channel `k : Fin 3` from a flattened
`100 × 3` state vector `Fin 300 → ℝ` (with optional bias `c` on the unused hidden units). -/
@[expose] def eulerCoupledSliceSubNet (k : Fin 3) (c : ℝ) : NeuralNetwork.ANN :=
  ⟨300, 100,
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun (j : Fin 1024) (l : Fin 300) ↦
          let p := (finProdFinEquiv (m := 100) (n := 3)).symm l
          if (j : ℕ) = 2 * (p.1 : ℕ) ∧ p.2 = k then 1
          else if (j : ℕ) = 2 * (p.1 : ℕ) + 1 ∧ p.2 = k then -1
          else 0,
        fun j ↦ if (j : ℕ) < 200 then 0 else c⟩
      (NeuralNetwork.ANNChain.single
        ⟨Matrix.of fun (i : Fin 100) (j : Fin 1024) ↦
            if (j : ℕ) = 2 * (i : ℕ) then 1
            else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1
            else 0,
          0⟩)⟩

@[simp, grind =]
lemma dims_eulerCoupledSliceSubNet (k : Fin 3) (c : ℝ) :
    (eulerCoupledSliceSubNet k c).dims = [300, 1024, 100] := rfl

@[simp, grind =]
lemma inDim_eulerCoupledSliceSubNet (k : Fin 3) (c : ℝ) :
    (eulerCoupledSliceSubNet k c).inDim = 300 := rfl

@[simp, grind =]
lemma outDim_eulerCoupledSliceSubNet (k : Fin 3) (c : ℝ) :
    (eulerCoupledSliceSubNet k c).outDim = 100 := rfl

@[simp, grind =]
theorem eulerCoupledSliceSubNet_realizeAt_relu (k : Fin 3) (c : ℝ) (x : Fin 300 → ℝ) :
    (eulerCoupledSliceSubNet k c).realizeAt NeuralNetwork.relu
        (inDim_eulerCoupledSliceSubNet k c) (outDim_eulerCoupledSliceSubNet k c) x =
      fun i ↦ x (finProdFinEquiv (i, k)) := by
  ext i
  change (∑ j : Fin 1024,
      (if (j : ℕ) = 2 * (i : ℕ) then (1 : ℝ)
        else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1 else 0) *
      NeuralNetwork.relu
        ((∑ l : Fin 300,
            (let p := (finProdFinEquiv (m := 100) (n := 3)).symm l
            if (j : ℕ) = 2 * (p.1 : ℕ) ∧ p.2 = k then (1 : ℝ)
              else if (j : ℕ) = 2 * (p.1 : ℕ) + 1 ∧ p.2 = k then -1 else 0) * x l) +
          (if (j : ℕ) < 200 then 0 else c))) + 0 = x (finProdFinEquiv (i, k))
  rw [add_zero]
  let j₀ : Fin 1024 := ⟨2 * i.1, by omega⟩
  let j₁ : Fin 1024 := ⟨2 * i.1 + 1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  let f : Fin 1024 → ℝ := fun j ↦
    (if (j : ℕ) = 2 * (i : ℕ) then (1 : ℝ)
      else if (j : ℕ) = 2 * (i : ℕ) + 1 then -1 else 0) *
    NeuralNetwork.relu
      ((∑ l : Fin 300,
          (let p := (finProdFinEquiv (m := 100) (n := 3)).symm l
          if (j : ℕ) = 2 * (p.1 : ℕ) ∧ p.2 = k then (1 : ℝ)
            else if (j : ℕ) = 2 * (p.1 : ℕ) + 1 ∧ p.2 = k then -1 else 0) * x l) +
        (if (j : ℕ) < 200 then 0 else c))
  have hsplit : ∑ j : Fin 1024, f j = f j₀ + f j₁ := by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase j₀) f
      (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩)
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hne0 : (j : ℕ) ≠ 2 * (i : ℕ) := fun h ↦ hj0 (Fin.ext h)
      have hne1 : (j : ℕ) ≠ 2 * (i : ℕ) + 1 := fun h ↦ hj1 (Fin.ext h)
      simp [f, hne0, hne1]
    rw [hrest, add_zero] at h2
    rw [← h1, ← h2]
  let l₀ : Fin 300 := finProdFinEquiv (i, k)
  have hinner0 : (∑ l : Fin 300,
      (let p := (finProdFinEquiv (m := 100) (n := 3)).symm l
      if (j₀ : ℕ) = 2 * (p.1 : ℕ) ∧ p.2 = k then (1 : ℝ)
        else if (j₀ : ℕ) = 2 * (p.1 : ℕ) + 1 ∧ p.2 = k then -1 else 0) * x l) = x l₀ := by
    rw [Finset.sum_eq_single l₀]
    · simp [l₀, j₀]
    · intro l _ hl
      have hsymm : (finProdFinEquiv (m := 100) (n := 3)).symm l ≠ (i, k) := by
        intro h
        exact hl ((finProdFinEquiv (m := 100) (n := 3)).symm_apply_eq.mp h)
      have hne0 : ¬((j₀ : ℕ) = 2 * (((finProdFinEquiv (m := 100) (n := 3)).symm l).1 : ℕ) ∧
          ((finProdFinEquiv (m := 100) (n := 3)).symm l).2 = k) := by
        rintro ⟨h1, h2⟩
        apply hsymm
        exact Prod.ext (Fin.ext (by
          dsimp only
          dsimp [j₀] at h1
          omega)) h2
      have hne1 : ¬((j₀ : ℕ) = 2 * (((finProdFinEquiv (m := 100) (n := 3)).symm l).1 : ℕ) + 1 ∧
          ((finProdFinEquiv (m := 100) (n := 3)).symm l).2 = k) := by
        rintro ⟨h1, _⟩
        dsimp [j₀] at h1
        omega
      simp [hne0, hne1]
    · intro hmem; exact absurd (Finset.mem_univ l₀) hmem
  have hinner1 : (∑ l : Fin 300,
      (let p := (finProdFinEquiv (m := 100) (n := 3)).symm l
      if (j₁ : ℕ) = 2 * (p.1 : ℕ) ∧ p.2 = k then (1 : ℝ)
        else if (j₁ : ℕ) = 2 * (p.1 : ℕ) + 1 ∧ p.2 = k then -1 else 0) * x l) = -x l₀ := by
    rw [Finset.sum_eq_single l₀]
    · simp [l₀, j₁]
    · intro l _ hl
      have hsymm : (finProdFinEquiv (m := 100) (n := 3)).symm l ≠ (i, k) := by
        intro h
        exact hl ((finProdFinEquiv (m := 100) (n := 3)).symm_apply_eq.mp h)
      have hne0 : ¬((j₁ : ℕ) = 2 * (((finProdFinEquiv (m := 100) (n := 3)).symm l).1 : ℕ) ∧
          ((finProdFinEquiv (m := 100) (n := 3)).symm l).2 = k) := by
        rintro ⟨h1, _⟩
        dsimp [j₁] at h1
        omega
      have hne1 : ¬((j₁ : ℕ) = 2 * (((finProdFinEquiv (m := 100) (n := 3)).symm l).1 : ℕ) + 1 ∧
          ((finProdFinEquiv (m := 100) (n := 3)).symm l).2 = k) := by
        rintro ⟨h1, h2⟩
        apply hsymm
        exact Prod.ext (Fin.ext (by
          dsimp only
          dsimp [j₁] at h1
          omega)) h2
      simp [hne0, hne1]
    · intro hmem; exact absurd (Finset.mem_univ l₀) hmem
  have hf₀ : f j₀ = NeuralNetwork.relu (x l₀) := by
    have hj₀_lt : 2 * (i : ℕ) < 200 := by omega
    have hj₀_eq : (j₀ : ℕ) = 2 * (i : ℕ) := rfl
    dsimp only [f]
    rw [hinner0, hj₀_eq]
    simp [hj₀_lt]
  have hf₁ : f j₁ = -NeuralNetwork.relu (-x l₀) := by
    have hj₁_lt : 2 * (i : ℕ) + 1 < 200 := by omega
    have hj₁_eq : (j₁ : ℕ) = 2 * (i : ℕ) + 1 := rfl
    dsimp only [f]
    rw [hinner1, hj₁_eq]
    simp [hj₁_lt]
  change ∑ j : Fin 1024, f j = x l₀
  rw [hsplit, hf₀, hf₁, ← sub_eq_add_neg, NeuralNetwork.relu_sub_relu_neg]

/-- Non-degenerate coupled `300`-input instantiation of `EulerMultiNet 300`: three distinct
`300 → 1024 → 100` ReLU networks reading the flattened `100 × 3` grid state and extracting the
density, velocity, and pressure profiles across all `100` spatial points. -/
@[expose] def eulerMultiNetCoupledExample : EulerMultiNet 300 :=
  ⟨eulerCoupledSliceSubNet 0 1, eulerCoupledSliceSubNet 1 2, eulerCoupledSliceSubNet 2 3,
    rfl, rfl, rfl⟩

@[simp, grind =]
theorem eulerMultiNetCoupledExample_realizePrimCoupled_relu (state : Fin 100 → Fin 3 → ℝ) :
    eulerMultiNetCoupledExample.realizePrimCoupled NeuralNetwork.relu state =
      (fun i ↦ state i 0, fun i ↦ state i 1, fun i ↦ state i 2) := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · exact (congrFun (eulerCoupledSliceSubNet_realizeAt_relu 0 1 (flattenSeq state)) i).trans
      (flattenSeq_finProdFinEquiv state i 0)
  · exact (congrFun (eulerCoupledSliceSubNet_realizeAt_relu 1 2 (flattenSeq state)) i).trans
      (flattenSeq_finProdFinEquiv state i 1)
  · exact (congrFun (eulerCoupledSliceSubNet_realizeAt_relu 2 3 (flattenSeq state)) i).trans
      (flattenSeq_finProdFinEquiv state i 2)

/-- On strictly positive initial density and pressure profiles (`0 < state j 0`, `0 < state j 2`)
with arbitrary velocities (even negative), `eulerMultiNetCoupledExample.realizeConsCoupled` under
`NeuralNetwork.relu` produces strictly admissible conservative states across all `100` grid
nodes. -/
theorem eulerMultiNetCoupledExample_mem_eulerAdmissibleSet (state : Fin 100 → Fin 3 → ℝ)
    (hρ : ∀ j, 0 < state j 0) (hp : ∀ j, 0 < state j 2) (j : Fin 100) :
    eulerVecToCons (eulerMultiNetCoupledExample.realizeConsCoupled NeuralNetwork.relu state j) ∈
      CompressibleEuler.eulerAdmissibleSet 1 := by
  refine eulerMultiNetCoupledExample.mem_eulerAdmissibleSet_realizeConsCoupled NeuralNetwork.relu
    state j ?_ ?_
  · rw [eulerMultiNetCoupledExample_realizePrimCoupled_relu]; exact hρ j
  · rw [eulerMultiNetCoupledExample_realizePrimCoupled_relu]; exact hp j

/-- ReLU identity network (`NeuralNetwork.ANN.idRelu d`) realizes the exact identity on `ℝ^d`
with `2 * d` hidden units (used for identity-preserving ReLU initialization). -/
@[expose] def idReluNet (d : ℕ) : NeuralNetwork.ANN := NeuralNetwork.ANN.idRelu d

lemma idReluNet_def (d : ℕ) : idReluNet d = NeuralNetwork.ANN.idRelu d := rfl

@[simp, grind =]
theorem idReluNet_realize (d : ℕ) (x : Fin d → ℝ) :
    (idReluNet d).realizeAt NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_idRelu d) (NeuralNetwork.ANN.outDim_idRelu d) x = x :=
  NeuralNetwork.ANN.realize_idRelu d x

/-- Iterating `idReluNet d` under `NeuralNetwork.relu` fixes every vector `x : Fin d → ℝ` across
all `k` steps of `fdNetRollout`. -/
theorem fdNetRollout_idReluNet (d : ℕ) (x : Fin d → ℝ) (k : ℕ) :
    fdNetRollout (fun _ v ↦ (idReluNet d).realizeAt NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_idRelu d) (NeuralNetwork.ANN.outDim_idRelu d) v) x k = x := by
  induction k with
  | zero => rfl
  | succ m ih => rw [fdNetRollout_succ, ih, idReluNet_realize]

end EulerArchitectures

end Papers.arxiv_2104_09625
