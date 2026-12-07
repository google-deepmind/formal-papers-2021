module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Xavier Boix, Kimberly
   Villalobos Carballo, Dick den Hertog, "Robust Upper Bounds for Adversarial Training",
   arXiv:2112.09279 (v1), https://arxiv.org/abs/2112.09279. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09279.Defs
public import Papers.arxiv_2112_09279.LossBounds
public import Papers.arxiv_2112_09279.MultiLayerRUB

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Papers.arxiv_2112_09279.ConjugateLemmas

/-!
# Local Linear Exactness, Multi-Layer RUB Empirical Loss, and Certified Classification

Formalizes two bridge results from `arXiv:2112.09279v2` under standard Lean axioms:

1. **Local exactness of the first-order approximation (`sec:ARUB`, lines 234–237)**:
   Whenever every hidden-layer pre-activation of an `(L + 1)`-layer ReLU network `reluMLPSpec r`
   is nonzero at `x`, `networkOutput r θ` agrees identically with an affine map on a neighborhood
   of `x`, is Fréchet-differentiable at `x`, and equals
   `networkOutput r θ x + networkJacobian r θ x *ᵥ δ` for sufficiently small perturbations `δ`
   around `0`.
2. **Multi-layer `L_1` RUB empirical loss and certified classification (`sec:appendixB`)**:
   `multilayerRubSampleLoss`, `multilayerRubEmpiricalLoss`, zero-radius recovery of
   `nominalEmpiricalLoss`, the dataset-level robust empirical loss upper bound
   `robustEmpiricalLoss_le_multilayerRubEmpiricalLoss`, and the multi-layer certified `L_1`
   classification criterion `multilayer_certified_class_of_rub_neg`.

## Main declarations

* `eventually_networkOutput_eq_add_clm`, `differentiableAt_networkOutput_of_preActivation_ne_zero`,
  `eventually_networkOutput_eq_linearApprox`.
* `propNetG_zero_radius`, `propNetGFinal_zero_radius`, `multilayerRubSampleLoss`,
  `multilayerRubSampleLoss_zero_radius`, `multilayerRubEmpiricalLoss`,
  `multilayerRubEmpiricalLoss_zero_radius`, `robustEmpiricalLoss_le_multilayerRubEmpiricalLoss`,
  `multilayer_certified_class_of_rub_neg`.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Section 4
(`sec:ARUB`, lines 234–237) and Section 5 / Appendix B (`eq:upper-bound`, lines 487–490;
Theorem `last_general`, lines 927–940).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_09279

open Filter Matrix Topology

/-! ### Local affine exactness of multi-layer ReLU networks away from activation boundaries -/

private noncomputable def matMulVecCLM {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

private theorem matMulVecCLM_apply {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) : matMulVecCLM M v = M *ᵥ v := rfl

private noncomputable def diagGateCLM {n : Type*} (g : n → ℝ) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ g j • ContinuousLinearMap.proj j

private theorem diagGateCLM_apply {n : Type*} (g v : n → ℝ) (j : n) :
    diagGateCLM g v j = g j * v j := rfl

private theorem eventually_reluVec_eq_diagGate {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {z : α → (ι → ℝ)} (hz_cont : Continuous z) {x : α} (hz_ne : ∀ j, z x j ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ j, reluVec (z y) j = signGate (z x) j * z y j := by
  have hcoord : ∀ j : ι, ∀ᶠ y in 𝓝 x, reluVec (z y) j = signGate (z x) j * z y j := by
    intro j
    rcases lt_or_gt_of_ne (hz_ne j) with hneg | hpos
    · have hsign : signGate (z x) j = 0 := by
        rw [signGate_apply, Real.sign_of_neg hneg]; norm_num
      have hev : ∀ᶠ y in 𝓝 x, z y j < 0 :=
        ((continuous_apply j).comp hz_cont).continuousAt.eventually (Iio_mem_nhds hneg)
      refine hev.mono fun y hy ↦ ?_
      rw [hsign, zero_mul, reluVec_apply, max_eq_right hy.le]
    · have hsign : signGate (z x) j = 1 := by
        rw [signGate_apply, Real.sign_of_pos hpos]; exact max_eq_left zero_le_one
      have hev : ∀ᶠ y in 𝓝 x, 0 < z y j :=
        ((continuous_apply j).comp hz_cont).continuousAt.eventually (Ioi_mem_nhds hpos)
      refine hev.mono fun y hy ↦ ?_
      rw [hsign, one_mul, reluVec_apply, max_eq_left hy.le]
  exact Filter.eventually_all.mpr hcoord

private theorem eventually_evalPrefix_eq_add_clm {L : ℕ} (r : Fin (L + 2) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (hz : ∀ i : Fin L, ∀ j : Fin (r i.castSucc.succ), preActivation r θ x i.castSucc j ≠ 0)
    (k : Fin (L + 2)) :
    ∃ A : (Fin (r 0) → ℝ) →L[ℝ] (Fin (r k) → ℝ),
      ∀ᶠ y in 𝓝 x,
        (reluMLPSpec r).evalPrefix θ y k = (reluMLPSpec r).evalPrefix θ x k + A (y - x) := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨ContinuousLinearMap.id ℝ _, Filter.Eventually.of_forall fun y ↦ ?_⟩
    rw [(reluMLPSpec r).evalPrefix_zero, (reluMLPSpec r).evalPrefix_zero]
    simp
  | succ i ih =>
    obtain ⟨A, hA⟩ := ih
    let W : Matrix (Fin (r i.succ)) (Fin (r i.castSucc)) ℝ := (θ i).1
    have hpre_eq : ∀ᶠ y in 𝓝 x,
        preActivation r θ y i = preActivation r θ x i + (matMulVecCLM W).comp A (y - x) := by
      refine hA.mono fun y hy ↦ ?_
      rw [preActivation_def, preActivation_def, hy, mulVec_add, ContinuousLinearMap.comp_apply,
        matMulVecCLM_apply]
      change W *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc + W *ᵥ A (y - x) + (θ i).2 =
        W *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc + (θ i).2 + W *ᵥ A (y - x)
      abel
    by_cases hi : i.val + 1 < L + 1
    · have hij : ∃ j : Fin L, j.castSucc = i := ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      obtain ⟨j, hj_eq⟩ := hij
      have hne_i : ∀ m : Fin (r i.succ), preActivation r θ x i m ≠ 0 := by
        subst hj_eq; exact hz j
      have hgate := eventually_reluVec_eq_diagGate (continuous_preActivation r θ i) hne_i
      let D : (Fin (r i.succ) → ℝ) →L[ℝ] (Fin (r i.succ) → ℝ) :=
        diagGateCLM (signGate (preActivation r θ x i))
      refine ⟨D.comp ((matMulVecCLM W).comp A), (hpre_eq.and hgate).mono fun y ⟨hy_pre, hy_g⟩ ↦ ?_⟩
      have hact : (reluMLPSpec r).evalPrefix θ y i.succ = reluVec (preActivation r θ y i) :=
        evalPrefix_succ_eq_reluVec_preActivation r θ y i hi
      have hact_x : (reluMLPSpec r).evalPrefix θ x i.succ = reluVec (preActivation r θ x i) :=
        evalPrefix_succ_eq_reluVec_preActivation r θ x i hi
      have hxg_x : ∀ m, reluVec (preActivation r θ x i) m =
          signGate (preActivation r θ x i) m * preActivation r θ x i m := by
        intro m
        rw [← hadamard_apply, hadamard_comm, hadamard_signGate_eq_reluVec]
      ext m
      rw [hact, hact_x, Pi.add_apply, hy_g m, hxg_x m, hy_pre, Pi.add_apply]
      change signGate (preActivation r θ x i) m *
          (preActivation r θ x i m + ((matMulVecCLM W).comp A (y - x)) m) =
        signGate (preActivation r θ x i) m * preActivation r θ x i m +
          diagGateCLM (signGate (preActivation r θ x i)) ((matMulVecCLM W).comp A (y - x)) m
      rw [diagGateCLM_apply]; ring
    · have hi_eq : i.val + 1 = L + 1 := by omega
      refine ⟨(matMulVecCLM W).comp A, hpre_eq.mono fun y hy ↦ ?_⟩
      have hev (u : Fin (r 0) → ℝ) :
          (reluMLPSpec r).evalPrefix θ u i.succ = preActivation r θ u i := by
        rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ_of_val_add_one_eq _ _ _ i hi_eq,
          preActivation_def]
      rw [hev y, hev x, hy]

/-- Whenever every hidden pre-activation of an `(L + 1)`-layer ReLU network is nonzero at `x`,
`networkOutput r θ` agrees identically with an affine map on a neighborhood of `x`. -/
theorem eventually_networkOutput_eq_add_clm {L : ℕ} (r : Fin (L + 2) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (hz : ∀ i : Fin L, ∀ j : Fin (r i.castSucc.succ), preActivation r θ x i.castSucc j ≠ 0) :
    ∃ A : (Fin (r 0) → ℝ) →L[ℝ] (Fin (r (Fin.last (L + 1))) → ℝ),
      ∀ᶠ y in 𝓝 x, networkOutput r θ y = networkOutput r θ x + A (y - x) := by
  obtain ⟨A, hA⟩ := eventually_evalPrefix_eq_add_clm r θ x hz (Fin.last (L + 1))
  refine ⟨A, hA.mono fun y hy ↦ ?_⟩
  rw [networkOutput_def, networkOutput_def, TauCeti.Neuromanifold.MLPSpec.realize_def,
    TauCeti.Neuromanifold.MLPSpec.realize_def, hy]

/-- Whenever every hidden pre-activation of an `(L + 1)`-layer ReLU network is nonzero at `x`,
`networkOutput r θ` is Fréchet-differentiable at `x`. -/
theorem differentiableAt_networkOutput_of_preActivation_ne_zero {L : ℕ} (r : Fin (L + 2) → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hz : ∀ i : Fin L, ∀ j : Fin (r i.castSucc.succ), preActivation r θ x i.castSucc j ≠ 0) :
    DifferentiableAt ℝ (networkOutput r θ) x := by
  obtain ⟨A, hA⟩ := eventually_networkOutput_eq_add_clm r θ x hz
  have haff : HasFDerivAt (fun y ↦ networkOutput r θ x + A (y - x)) A x := by
    have hsub : HasFDerivAt (fun y ↦ A (y - x)) A x := by
      have hid := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) x x)
      simpa using A.hasFDerivAt.comp x hid
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (networkOutput r θ x) x).add hsub
  exact (haff.congr_of_eventuallyEq hA).differentiableAt

/-- Exactness of the first-order Jacobian approximation for small perturbations (`sec:ARUB`):
whenever every hidden pre-activation is nonzero at `x`, `networkOutput r θ (x + δ)` equals
`networkOutput r θ x + networkJacobian r θ x *ᵥ δ` for all sufficiently small `δ`. -/
theorem eventually_networkOutput_eq_linearApprox {L : ℕ} (r : Fin (L + 2) → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hz : ∀ i : Fin L, ∀ j : Fin (r i.castSucc.succ), preActivation r θ x i.castSucc j ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : Fin (r 0) → ℝ),
      networkOutput r θ (x + δ) = networkOutput r θ x + networkJacobian r θ x *ᵥ δ := by
  obtain ⟨A, hA⟩ := eventually_networkOutput_eq_add_clm r θ x hz
  have haff : HasFDerivAt (fun y ↦ networkOutput r θ x + A (y - x)) A x := by
    have hsub : HasFDerivAt (fun y ↦ A (y - x)) A x := by
      have hid := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) x x)
      simpa using A.hasFDerivAt.comp x hid
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (networkOutput r θ x) x).add hsub
  have hfderiv : fderiv ℝ (networkOutput r θ) x = A :=
    (haff.congr_of_eventuallyEq hA).fderiv
  have hdiff := differentiableAt_networkOutput_of_preActivation_ne_zero r θ hz
  have hshift : Tendsto (fun δ : Fin (r 0) → ℝ ↦ x + δ) (𝓝 0) (𝓝 x) := by
    have ht : ContinuousAt (fun δ : Fin (r 0) → ℝ ↦ x + δ) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using ht.tendsto
  refine (hshift.eventually hA).mono fun δ hδ ↦ ?_
  rw [hδ, add_sub_cancel_left, ← hfderiv,
    fderiv_networkOutput_eq_mulVec_networkJacobian r θ hdiff δ]

/-! ### Multi-layer `L_1` RUB empirical loss, zero-radius recovery, and certification -/

/-- At zero radius `a = 0` and `t = nominalSignGate r θ x`, `propNetG` at `sgn ∈ {1, -1}`
coincides with `sgn • preActivation r θ x i.castSucc`. -/
theorem propNetG_zero_radius {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (m : Fin (r 0)) (i : Fin (L + 1)) :
    propNetG r θ x (nominalSignGate r θ x) m 0 i 1 = preActivation r θ x i.castSucc ∧
      propNetG r θ x (nominalSignGate r θ x) m 0 i (-1) = -preActivation r θ x i.castSucc := by
  induction i using Fin.induction with
  | zero =>
    have hpre : preActivation r θ x (0 : Fin (L + 1)).castSucc = (θ 0).1 *ᵥ x + (θ 0).2 := by
      rw [preActivation_def]
      congr 2
      exact (reluMLPSpec r).evalPrefix_zero θ x
    rw [propNetG_zero, propNetG_zero, zero_smul, zero_add, one_smul, neg_one_smul, hpre]
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨ih1, ihm1⟩ := ih
    let W := (θ j.castSucc.succ).1
    let b := (θ j.castSucc.succ).2
    let z := preActivation r θ x j.castSucc.castSucc
    have hgate : hadamard (-z) (nominalSignGate r θ x j.castSucc) = -reluVec z := by
      rw [nominalSignGate_apply]
      ext p
      rw [hadamard_apply, Pi.neg_apply, Pi.neg_apply, neg_mul, ← hadamard_apply,
        hadamard_signGate_eq_reluVec]
    have hpos_step : propNetG r θ x (nominalSignGate r θ x) m 0 j.succ 1 =
        W *ᵥ reluVec z + b := by
      rw [propNetG_succ, ih1, ihm1, hgate, one_smul, one_smul, neg_one_smul, posPartMatrix_neg]
      simp only [mulVec_neg]
      rw [← sub_eq_add_neg, ← sub_mulVec, posPartMatrix_sub_negPartMatrix]
    have hneg_step : propNetG r θ x (nominalSignGate r θ x) m 0 j.succ (-1) =
        -(W *ᵥ reluVec z + b) := by
      rw [propNetG_succ, ih1, ihm1, hgate, neg_one_smul, neg_neg, one_smul, neg_one_smul]
      simp only [mulVec_neg]
      rw [posPartMatrix_neg]
      have hsub : negPartMatrix W *ᵥ reluVec z + -(posPartMatrix W *ᵥ reluVec z) + -b =
          -((posPartMatrix W - negPartMatrix W) *ᵥ reluVec z + b) := by
        rw [sub_mulVec]; abel
      rw [hsub, posPartMatrix_sub_negPartMatrix]
    have hsucc : preActivation r θ x j.succ.castSucc = W *ᵥ reluVec z + b :=
      preActivation_succ r θ x j.castSucc
    exact ⟨hpos_step.trans hsucc.symm, hneg_step.trans (congrArg Neg.neg hsucc.symm)⟩

/-- At zero radius `a = 0` and `t = nominalSignGate r θ x`, `propNetGFinal` equals the nominal
logit margin `networkOutput r θ x k - networkOutput r θ x y`. -/
theorem propNetGFinal_zero_radius {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last (L + 2)))) (m : Fin (r 0)) :
    propNetGFinal r θ x y k (nominalSignGate r θ x) 0 m =
      networkOutput r θ x k - networkOutput r θ x y := by
  obtain ⟨hpos, hneg⟩ := propNetG_zero_radius r θ x m (Fin.last L)
  let z := preActivation r θ x (Fin.last L).castSucc
  have hgate : hadamard (-z) (nominalSignGate r θ x (Fin.last L)) = -reluVec z := by
    rw [nominalSignGate_apply]
    ext p
    rw [hadamard_apply, Pi.neg_apply, Pi.neg_apply, neg_mul, ← hadamard_apply,
      hadamard_signGate_eq_reluVec]
  rw [propNetGFinal_apply, hpos, hneg, hgate, dotProduct_neg, ← sub_eq_add_neg,
    ← dotProduct_mulVec_reluVec_decomp, ← dotProduct_add]
  have hout : networkOutput r θ x =
      (θ (Fin.last (L + 1))).1 *ᵥ reluVec z + (θ (Fin.last (L + 1))).2 := by
    rw [networkOutput_eq_preActivation_last]
    exact preActivation_succ r θ x (Fin.last L)
  rw [← hout, dotProduct_classContrast]

/-- Sample-level multi-layer `L_1` Robust Upper Bound (RUB) cross-entropy surrogate at
`t = nominalSignGate r θ x`. -/
noncomputable def multilayerRubSampleLoss {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y : Fin (r (Fin.last (L + 2)))) (ρ : ℝ) : ℝ :=
  Real.log (∑ k : Fin (r (Fin.last (L + 2))), Real.exp
    (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
      max (propNetGFinal r θ x y k (nominalSignGate r θ x) ρ m)
          (propNetGFinal r θ x y k (nominalSignGate r θ x) (-ρ) m)))

/-- Unapplied definition of `multilayerRubSampleLoss`. -/
theorem multilayerRubSampleLoss_def {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y : Fin (r (Fin.last (L + 2)))) :
    multilayerRubSampleLoss r θ x y = fun ρ ↦
      Real.log (∑ k : Fin (r (Fin.last (L + 2))), Real.exp
        (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (propNetGFinal r θ x y k (nominalSignGate r θ x) ρ m)
              (propNetGFinal r θ x y k (nominalSignGate r θ x) (-ρ) m))) := by rfl

/-- Pointwise evaluation of `multilayerRubSampleLoss`. -/
@[grind =]
theorem multilayerRubSampleLoss_apply {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y : Fin (r (Fin.last (L + 2)))) (ρ : ℝ) :
    multilayerRubSampleLoss r θ x y ρ =
      Real.log (∑ k : Fin (r (Fin.last (L + 2))), Real.exp
        (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (propNetGFinal r θ x y k (nominalSignGate r θ x) ρ m)
              (propNetGFinal r θ x y k (nominalSignGate r θ x) (-ρ) m))) := by rfl

/-- At zero perturbation radius `ρ = 0`, `multilayerRubSampleLoss` equals nominal
`crossEntropyLoss y (networkOutput r θ x)`. -/
@[simp]
theorem multilayerRubSampleLoss_zero_radius {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (y : Fin (r (Fin.last (L + 2)))) :
    multilayerRubSampleLoss r θ x y 0 = crossEntropyLoss y (networkOutput r θ x) := by
  rw [multilayerRubSampleLoss_apply, crossEntropyLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [neg_zero, max_self, propNetGFinal_zero_radius, Finset.sup'_const]

/-- Dataset-level empirical multi-layer `L_1` Robust Upper Bound (RUB) cross-entropy objective. -/
noncomputable def multilayerRubEmpiricalLoss {L N : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (ρ : ℝ) (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, multilayerRubSampleLoss r θ (data n).1 (data n).2 ρ

/-- Unapplied definition of `multilayerRubEmpiricalLoss`. -/
theorem multilayerRubEmpiricalLoss_def {L N : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)] (ρ : ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last (L + 2)))) :
    multilayerRubEmpiricalLoss r ρ data = fun θ ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, multilayerRubSampleLoss r θ (data n).1 (data n).2 ρ := by rfl

/-- Pointwise evaluation of `multilayerRubEmpiricalLoss`. -/
@[grind =]
theorem multilayerRubEmpiricalLoss_apply {L N : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)] (ρ : ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) :
    multilayerRubEmpiricalLoss r ρ data θ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, multilayerRubSampleLoss r θ (data n).1 (data n).2 ρ := by rfl

/-- At zero perturbation radius `ρ = 0`, `multilayerRubEmpiricalLoss` coincides with
`nominalEmpiricalLoss r crossEntropyLoss data`. -/
@[simp]
theorem multilayerRubEmpiricalLoss_zero_radius {L N : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) :
    multilayerRubEmpiricalLoss r 0 data θ = nominalEmpiricalLoss r crossEntropyLoss data θ := by
  rw [multilayerRubEmpiricalLoss_apply, nominalEmpiricalLoss_apply]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ multilayerRubSampleLoss_zero_radius r θ (data n).1 (data n).2

/-- Exact dataset-level `L_1` cross-entropy upper bound over `lpBall 1 ρ` (`0 ≤ ρ`) for any
`(L + 2)`-layer ReLU network. -/
theorem robustEmpiricalLoss_le_multilayerRubEmpiricalLoss {L N : ℕ} (r : Fin (L + 3) → ℕ)
    [NeZero (r 0)] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last (L + 2))))
    (θ : (reluMLPSpec r).Parameters) :
    robustEmpiricalLoss r crossEntropyLoss (lpBall 1 ρ) data θ ≤
      multilayerRubEmpiricalLoss r ρ data θ := by
  rw [robustEmpiricalLoss_apply, multilayerRubEmpiricalLoss_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact sSup_crossEntropyLoss_le_multilayerRub r θ (data n).1 (data n).2 hρ
    (nominalSignGate_mem_multiUnitBox r θ (data n).1)

/-- Certified `L_1`-ball classification criterion for an `(L + 2)`-layer ReLU network: if the
closed-form `propNetGFinal` bound at `t ∈ multiUnitBox r` is strictly negative for every `k ≠ y`,
then `y` strictly dominates every competing class logit throughout `lpBall 1 ρ`. -/
theorem multilayer_certified_class_of_rub_neg {L : ℕ} (r : Fin (L + 3) → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last (L + 2))))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : GateTuple r} (ht : t ∈ multiUnitBox r)
    (hcert : ∀ k : Fin (r (Fin.last (L + 2))), k ≠ y →
      (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (propNetGFinal r θ x y k t ρ m) (propNetGFinal r θ x y k t (-ρ) m)) < 0)
    {δ : Fin (r 0) → ℝ} (hδ : δ ∈ lpBall 1 ρ) {k : Fin (r (Fin.last (L + 2)))} (hk : k ≠ y) :
    networkOutput r θ (x + δ) k < networkOutput r θ (x + δ) y := by
  have hout : Continuous (fun δ' : Fin (r 0) → ℝ ↦ networkOutput r θ (x + δ')) :=
    (continuous_networkOutput r θ).comp (continuous_const.add continuous_id)
  have hcont : Continuous
      (fun δ' : Fin (r 0) → ℝ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ'))) := by
    simp only [dotProduct_classContrast]
    exact ((continuous_apply k).comp hout).sub ((continuous_apply y).comp hout)
  have hbdd : BddAbove
      ((fun δ' ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ'))) '' lpBall 1 ρ) :=
    ((isCompact_lpBall (p := 1) le_rfl ρ).image hcont).bddAbove
  have hlt : dotProduct (classContrast y k) (networkOutput r θ (x + δ)) < 0 :=
    ((le_csSup hbdd ⟨δ, hδ, rfl⟩).trans
      (theorem4_multilayer_l1_ub_of_mem_multiUnitBox r θ x y k hρ ht)).trans_lt (hcert k hk)
  rw [dotProduct_classContrast] at hlt
  exact sub_lt_zero.mp hlt

end Papers.arxiv_2112_09279
