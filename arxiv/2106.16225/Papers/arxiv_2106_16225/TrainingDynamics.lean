module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidak Pal Singh, Gregor Bachmann, Thomas
   Hofmann, "Analytic Insights into Structure and Rank of Neural Network Hessian Maps",
   arXiv:2106.16225 (v2), https://arxiv.org/abs/2106.16225. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_16225.HessianStructure
public import Papers.arxiv_2106_16225.Tools
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Training Dynamics, Weight Rank Invariance, and Loss Hessian Collapse

Gradient-flow training dynamics, conservation of layer balancedness, Jacobi's determinant formula,
determinant evolution, exact weight-matrix rank invariance, and asymptotic collapse of the loss
Hessian onto the outer-product Hessian from Section 6 (`main.tex:463-485`, Lemma 8
`\label{lemma:evolve}`) and Appendix S5 (`supplementary.tex:1047-1107`,
Lemma `\label{det_dynamics}`) of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into
Structure and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean
axioms.

## Main declarations
* `empiricalInputCov`, `empiricalCrossCov`, `DeepLinearNet.empiricalLoss`, `IsBinaryLabel`,
  `HasCenteredClasses`, `empiricalCrossCov_eq_zero`,
  `DeepLinearNet.empiricalGradLayer_eq_expectedGradLayer`.
* `IsGradientFlow`, `DeepLinearNet.IsBalanced`, `isBalanced_of_isGradientFlow`,
  `DeepLinearNet.suffixChainBwd_mul_suffixChain_eq_pow`, `DeepLinearNet.layerFlowFactor`.
* `hasDerivAt_det_eq_trace_adjugate_mul`, `hasDerivWithinAt_det_weights_of_isGradientFlow`,
  `det_weights_eq_exp_mul_of_isGradientFlow`, `rank_weights_eq_of_isGradientFlow`,
  `rank_weights_eq_of_isGradientFlow_empirical`, `exists_nondegenerate_balanced_centered_dataset`.
* `DeepLinearNet.functionalHessian_zero`, `DeepLinearNet.lossHessian_zero`,
  `tendsto_functionalHessian_zero_of_isBounded`,
  `tendsto_lossHessian_sub_outerHessian_zero_of_isBounded`.

## Source correspondence

* Section 6 (`\label{sec:rank-evolution}`, `main.tex:463-485`) and Appendix S5
  (`\label{supp:evol-proof}`, `supplementary.tex:1047-1107`):
  * Lemma 8 (`\label{lemma:evolve}`, `main.tex:468-471`, `supplementary.tex:1051-1054`):
    `rank_weights_eq_of_isGradientFlow`, `rank_weights_eq_of_isGradientFlow_empirical`,
    `rank_weights_eq_of_mean_eq_zero`, `exists_nondegenerate_balanced_centered_dataset`.
  * Balancedness conservation lemma (`supplementary.tex:1056-1062`):
    `isBalanced_of_isGradientFlow`, `DeepLinearNet.suffixChainBwd_mul_suffixChain_eq_pow`.
  * Jacobi determinant formula (`\label{det_dynamics}`, `supplementary.tex:1065-1073`):
    `hasDerivAt_det_eq_trace_adjugate_mul`, `mul_adjugate_and_adjugate_mul`,
    `hasDerivWithinAt_det_weights_of_isGradientFlow`, `det_weights_eq_exp_mul_of_isGradientFlow`.
  * Consequence at convergence (`main.tex:484-485`, `supplementary.tex:1099`):
    `DeepLinearNet.functionalHessian_zero`, `DeepLinearNet.lossHessian_zero`,
    `tendsto_functionalHessian_zero_of_isBounded`,
    `tendsto_lossHessian_sub_outerHessian_zero_of_isBounded`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225
open Matrix Set Filter

/-! ### 1. Empirical dataset covariances, empirical gradient, and centered classes -/

/-- Empirical input second-moment matrix $\Sigma_{xx} = \frac{1}{N} \sum_{i=1}^N x_i x_i^\top$. -/
noncomputable def empiricalInputCov {N d : ℕ} (x : Fin N → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i)

/-- Empirical target-input cross-covariance $\frac{1}{N} \sum_{i=1}^N y_i x_i^\top$. -/
noncomputable def empiricalCrossCov {N d K : ℕ} (x : Fin N → Fin d → ℝ) (y : Fin N → Fin K → ℝ) :
    Matrix (Fin K) (Fin d) ℝ := (1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (y i) (x i)

/-- Definitional expansion of `empiricalInputCov`. -/
theorem empiricalInputCov_def {N d : ℕ} (x : Fin N → Fin d → ℝ) :
    empiricalInputCov x = (1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i) := rfl

/-- Definitional expansion of `empiricalCrossCov`. -/
theorem empiricalCrossCov_def {N d K : ℕ} (x : Fin N → Fin d → ℝ) (y : Fin N → Fin K → ℝ) :
    empiricalCrossCov x y = (1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (y i) (x i) := rfl

@[simp, grind =] theorem empiricalInputCov_apply {N d : ℕ} (x : Fin N → Fin d → ℝ) (a b : Fin d) :
    empiricalInputCov x a b = (1 / (N : ℝ)) * ∑ i : Fin N, x i a * x i b := by
  simp [empiricalInputCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp, grind =] theorem empiricalCrossCov_apply {N d K : ℕ} (x : Fin N → Fin d → ℝ)
    (y : Fin N → Fin K → ℝ) (c : Fin K) (j : Fin d) :
    empiricalCrossCov x y c j = (1 / (N : ℝ)) * ∑ i : Fin N, y i c * x i j := by
  simp [empiricalCrossCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical input second-moment matrix is symmetric. -/
theorem isSymm_empiricalInputCov {N d : ℕ} (x : Fin N → Fin d → ℝ) :
    (empiricalInputCov x).IsSymm := by ext a b; simp [mul_comm]

/-- Binary `{0, 1}` class-membership labels $y_{ic} \in \{0, 1\}$. -/
def IsBinaryLabel {N K : ℕ} (y : Fin N → Fin K → ℝ) : Prop :=
  ∀ (i : Fin N) (c : Fin K), y i c = 0 ∨ y i c = 1

/-- Centered-class condition $\sum_{i : y_{ic} = 1} x_i = 0$ for each class $c$. -/
def HasCenteredClasses {N d K : ℕ} (x : Fin N → Fin d → ℝ) (y : Fin N → Fin K → ℝ) : Prop :=
  ∀ c : Fin K, ∑ i ∈ Finset.univ.filter (fun i ↦ y i c = 1), x i = 0

/-- For `0 < N`, `HasCenteredClasses x y` is equivalent to $\frac{1}{N} \sum_{y_{ic}=1} x_i = 0$. -/
theorem hasCenteredClasses_iff_mean_eq_zero {N d K : ℕ} (hN : 0 < N)
    (x : Fin N → Fin d → ℝ) (y : Fin N → Fin K → ℝ) : HasCenteredClasses x y ↔
      ∀ c : Fin K, (1 / (N : ℝ)) • ∑ i ∈ Finset.univ.filter (fun i ↦ y i c = 1), x i = 0 := by
  have hN0 : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  exact ⟨fun h c ↦ by simp [h c], fun h c ↦ (smul_eq_zero.mp (h c)).resolve_left hN0⟩

/-- Under binary `{0, 1}` labels and centered classes, `empiricalCrossCov x y = 0`. -/
theorem empiricalCrossCov_eq_zero {N d K : ℕ} {x : Fin N → Fin d → ℝ} {y : Fin N → Fin K → ℝ}
    (hy : IsBinaryLabel y) (hc : HasCenteredClasses x y) : empiricalCrossCov x y = 0 := by
  ext c j; rw [empiricalCrossCov_apply, Matrix.zero_apply]
  have hterm : ∀ i : Fin N, y i c * x i j = if y i c = 1 then x i j else 0 := fun i ↦ by
    rcases hy i c with h | h <;> simp [h]
  have hsum : (∑ i : Fin N, y i c * x i j) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ y i c = 1), x i) j := by
    simp [hterm, Finset.sum_apply, Finset.sum_filter]
  rw [hsum, hc c, Pi.zero_apply, mul_zero]

namespace DeepLinearNet
variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Empirical mean-squared-error loss $\mathcal{L}_S(\theta) = \frac{1}{N} \sum_{i=1}^N \ell_i$. -/
noncomputable def empiricalLoss {N : ℕ} (W : DeepLinearNet L M)
    (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, W.sampleLoss (x i) (y i)

/-- Empirical layer-`k` gradient $\nabla_{W^k} \mathcal{L}_S(\theta)$. -/
noncomputable def empiricalGradLayer {N : ℕ} (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N, W.sampleGradLayer k (x i) (y i)

/-- Definitional expansion of `DeepLinearNet.empiricalLoss`. -/
theorem empiricalLoss_def {N : ℕ} (W : DeepLinearNet L M)
    (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    W.empiricalLoss x y = (1 / (N : ℝ)) * ∑ i : Fin N, W.sampleLoss (x i) (y i) := rfl

/-- Fréchet derivative of `empiricalLoss` with respect to layer `k` weights along `vecRow ΔWk`. -/
theorem fderiv_empiricalLoss_updateLayer_vecRow_apply {N : ℕ} (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ)
    (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    fderiv ℝ (fun w ↦ (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).empiricalLoss x y)
      (vecRow (W.weights k)) (vecRow ΔWk) =
      ∑ p, ∑ q, W.empiricalGradLayer k x y p q * ΔWk p q := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    (W.hasFDerivAt_sampleLoss_updateLayer_vecRow k (x i) (y i)).differentiableAt.hasFDerivAt
  have hsc := (hsum.const_mul (1 / (N : ℝ))).fderiv
  change (fderiv ℝ (fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N,
      (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss (x i) (y i))
      (vecRow (W.weights k))) (vecRow ΔWk) = _
  rw [hsc]; simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, W.fderiv_sampleLoss_updateLayer_vecRow_apply k _ _ ΔWk, empiricalGradLayer,
    Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The empirical layer gradient equals `expectedGradLayer` at empirical covariances. -/
theorem empiricalGradLayer_eq_expectedGradLayer {N : ℕ} (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    W.empiricalGradLayer k x y =
      W.expectedGradLayer (empiricalInputCov x) (empiricalCrossCov x y) k := by
  simp only [empiricalGradLayer, sampleGradLayer_eq_mul_sub_mul, expectedGradLayer_def,
    residualCovariance_def, empiricalInputCov_def, empiricalCrossCov_def, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib,
    smul_sub, Matrix.smul_mul]
end DeepLinearNet

/-! ### 2. Gradient flow, conservation of balancedness, and Gram power contraction -/

/-- Continuous-time forward gradient flow $\dot W^l_t = -\eta \nabla_{W^l} \mathcal{L}(W_t)$ for
forward training time $t \in [0, \infty)$. -/
def IsGradientFlow {L : ℕ} {M : Fin (L + 1) → ℕ} (η : ℝ) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (Wt : ℝ → DeepLinearNet L M) : Prop :=
  ∀ (l : Fin L), ∀ t ∈ Ici (0 : ℝ), ∀ (i : Fin (M l.succ)) (j : Fin (M l.castSucc)),
    HasDerivWithinAt (fun s ↦ (Wt s).weights l i j)
      ((-η • (Wt t).expectedGradLayer Sxx Syx l) i j) (Ici 0) t

/-- Definitional expansion of `IsGradientFlow`. -/
theorem isGradientFlow_def {L : ℕ} {M : Fin (L + 1) → ℕ} (η : ℝ)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (Wt : ℝ → DeepLinearNet L M) :
    IsGradientFlow η Sxx Syx Wt ↔
      ∀ (l : Fin L), ∀ t ∈ Ici (0 : ℝ), ∀ (i : Fin (M l.succ)) (j : Fin (M l.castSucc)),
        HasDerivWithinAt (fun s ↦ (Wt s).weights l i j)
          ((-η • (Wt t).expectedGradLayer Sxx Syx l) i j) (Ici 0) t := Iff.rfl

namespace DeepLinearNet
/-- Layer-balancedness $(W^{k+1})^\top W^{k+1} = W^k (W^k)^\top$ across adjacent layers. -/
def IsBalanced {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M) : Prop :=
  ∀ (k k' : Fin L) (h : k.succ = k'.castSucc),
    ((W.weights k')ᵀ * W.weights k').submatrix
      (Fin.cast (congrArg M h)) (Fin.cast (congrArg M h)) = W.weights k * (W.weights k)ᵀ

/-- Definitional expansion of `DeepLinearNet.IsBalanced`. -/
theorem isBalanced_def {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M) :
    W.IsBalanced ↔ ∀ (k k' : Fin L) (h : k.succ = k'.castSucc),
      ((W.weights k')ᵀ * W.weights k').submatrix
        (Fin.cast (congrArg M h)) (Fin.cast (congrArg M h)) = W.weights k * (W.weights k)ᵀ :=
  Iff.rfl

/-- Square-network characterization of `IsBalanced` without index casts. -/
@[simp, grind =] theorem isBalanced_square_iff {L m : ℕ} (W : DeepLinearNet L (fun _ ↦ m)) :
    W.IsBalanced ↔ ∀ (k k' : Fin L), k.1 + 1 = k'.1 →
      (W.weights k')ᵀ * W.weights k' = W.weights k * (W.weights k)ᵀ :=
  ⟨fun h k k' hk ↦ by simpa using h k k' (Fin.ext hk),
    fun h k k' hk ↦ by simpa using h k k' (congrArg Fin.val hk)⟩

private lemma prefixChain_submatrix_of_succ_eq_castSucc {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) {k k' : Fin L} (h : k.succ = k'.castSucc) :
    (W.prefixChain k').submatrix (Fin.cast (congrArg M h)) id = W.weights k * W.prefixChain k := by
  have haux : ∀ (j : Fin (L + 1)) (hj : k.succ = j),
      (W.weightChainFwd j 0 (Fin.zero_le j)).submatrix (Fin.cast (congrArg M hj)) id =
        W.weights k * W.prefixChain k := fun j hj ↦ by
    subst hj; simp [prefixChain_def, weightChainFwd_succ_left]
  exact haux k'.castSucc h

private lemma suffixChain_eq_submatrix_of_succ_eq_castSucc {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) {k k' : Fin L} (h : k.succ = k'.castSucc) : W.suffixChain k =
      (W.suffixChain k' * W.weights k').submatrix id (Fin.cast (congrArg M h)) := by
  have haux : ∀ (i : Fin (L + 1)) (hi : i = k'.castSucc), W.weightChainFwd (Fin.last L) i
      (Fin.le_last i) = (W.suffixChain k' * W.weights k').submatrix id (Fin.cast (congrArg M hi)) :=
    fun i hi ↦ by
      subst hi; simpa [suffixChain_def] using W.weightChainFwd_succ_right k' (Fin.le_last _)
  exact haux k.succ h

/-- Adjacent-layer gradient coupling `(W^{k'})ᵀ G^{k'} = G^k (W^k)ᵀ` for `k.succ = k'.castSucc`. -/
theorem transpose_weights_mul_expectedGradLayer_submatrix {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) {k k' : Fin L} (h : k.succ = k'.castSucc) :
    ((W.weights k')ᵀ * W.expectedGradLayer Sxx Syx k').submatrix
        (Fin.cast (congrArg M h)) (Fin.cast (congrArg M h)) =
      W.expectedGradLayer Sxx Syx k * (W.weights k)ᵀ := by
  let e := Fin.cast (congrArg M h)
  have hp := congrArg Matrix.transpose (W.prefixChain_submatrix_of_succ_eq_castSucc h)
  have hs := congrArg Matrix.transpose (W.suffixChain_eq_submatrix_of_succ_eq_castSucc h)
  simp only [Matrix.transpose_submatrix, Matrix.transpose_mul, transpose_prefixChain,
    transpose_suffixChain] at hp hs
  calc ((W.weights k')ᵀ * W.expectedGradLayer Sxx Syx k').submatrix e e
      = ((W.weights k')ᵀ * W.suffixChainBwd k').submatrix e id *
          W.residualCovariance Sxx Syx * (W.prefixChainBwd k').submatrix id e := by
        rw [expectedGradLayer_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
    _ = W.suffixChainBwd k * W.residualCovariance Sxx Syx *
          (W.prefixChainBwd k * (W.weights k)ᵀ) := by rw [← hs, hp]
    _ = W.expectedGradLayer Sxx Syx k * (W.weights k)ᵀ := by
        simp [expectedGradLayer_def, Matrix.mul_assoc]
end DeepLinearNet

private lemma eq_at_zero_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  let u : ℝ → ℝ := fun s ↦ g s - g 0
  have hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u 0 (Icc 0 t) s := fun s hs ↦
    ((hg s hs.1).sub_const (g 0)).mono Icc_subset_Ici_self
  have hb := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (K := 0) (δ := 0) (ε := 0)
    ⟨le_rfl, ht⟩ hu (by simp [u]) (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

/-- **Conservation of balancedness** along any rectangular forward gradient flow ($t \ge 0$). -/
theorem isBalanced_of_isGradientFlow {L : ℕ} {M : Fin (L + 1) → ℕ} {η : ℝ}
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} {Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ}
    {Wt : ℝ → DeepLinearNet L M} (hflow : IsGradientFlow η Sxx Syx Wt)
    (hbal : (Wt 0).IsBalanced) {t : ℝ} (ht : 0 ≤ t) : (Wt t).IsBalanced := fun k k' h ↦ by
  let e : Fin (M k.succ) → Fin (M k'.castSucc) := Fin.cast (congrArg M h)
  suffices hdef : (((Wt t).weights k')ᵀ * (Wt t).weights k').submatrix e e -
      (Wt t).weights k * ((Wt t).weights k)ᵀ =
    (((Wt 0).weights k')ᵀ * (Wt 0).weights k').submatrix e e -
      (Wt 0).weights k * ((Wt 0).weights k)ᵀ by
    rw [show e = Fin.cast (congrArg M h) from rfl] at hdef
    rw [hbal k k' h, sub_self] at hdef; exact sub_eq_zero.mp hdef
  ext a b
  let g : ℝ → ℝ := fun s ↦ (∑ r, (Wt s).weights k' r (e a) * (Wt s).weights k' r (e b)) -
    ∑ c, (Wt s).weights k a c * (Wt s).weights k b c
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
    have h1 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun r (_ : r ∈ Finset.univ) ↦
      (hflow k' s hs r (e a)).mul (hflow k' s hs r (e b))
    have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ Finset.univ) ↦
      (hflow k s hs a c).mul (hflow k s hs b c)
    have hab := congr_fun (congr_fun
      ((Wt s).transpose_weights_mul_expectedGradLayer_submatrix Sxx Syx h) a) b
    have hba := congr_fun (congr_fun
      ((Wt s).transpose_weights_mul_expectedGradLayer_submatrix Sxx Syx h) b) a
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply] at hab hba
    convert h1.sub h2 using 1
    trans (-η * ((∑ r, (Wt s).weights k' r (e b) * (Wt s).expectedGradLayer Sxx Syx k' r (e a)) +
        ∑ r, (Wt s).weights k' r (e a) * (Wt s).expectedGradLayer Sxx Syx k' r (e b))) -
      (-η * ((∑ c, (Wt s).expectedGradLayer Sxx Syx k b c * (Wt s).weights k a c) +
        ∑ c, (Wt s).expectedGradLayer Sxx Syx k a c * (Wt s).weights k b c))
    · rw [show e = Fin.cast (congrArg M h) from rfl, hba, hab, sub_self]
    · simp only [Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change g t = g 0
  exact eq_at_zero_of_hasDerivWithinAt_zero_Ici hg ht

private lemma transpose_mul_pow_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : ℕ) : Aᵀ * (A * Aᵀ) ^ d * A = (Aᵀ * A) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc Aᵀ * (A * Aᵀ) ^ (d + 1) * A
        = (Aᵀ * A) * (Aᵀ * (A * Aᵀ) ^ d * A) := by rw [pow_succ']; simp [Matrix.mul_assoc]
      _ = (Aᵀ * A) ^ (d + 2) := by rw [ih, ← pow_succ']

private lemma pow_mul_transpose_mul_self_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : ℕ) : (A * Aᵀ) ^ d * A = A * (Aᵀ * A) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc (A * Aᵀ) ^ (d + 1) * A
        = ((A * Aᵀ) ^ d * A) * (Aᵀ * A) := by rw [pow_succ]; simp [Matrix.mul_assoc]
      _ = A * (Aᵀ * A) ^ (d + 1) := by rw [ih, pow_succ, Matrix.mul_assoc]

namespace DeepLinearNet
/-- **Balanced suffix Gram power contraction** on a square network of width `m`. -/
theorem suffixChainBwd_mul_suffixChain_eq_pow {L m : ℕ}
    (W : DeepLinearNet L (fun _ ↦ m)) (hbal : W.IsBalanced) (l : Fin L) :
    W.suffixChainBwd l * W.suffixChain l = (W.weights l * (W.weights l)ᵀ) ^ (L - 1 - l.1) := by
  generalize hd : L - 1 - l.1 = d
  induction d generalizing l with
  | zero =>
    have hlast : l.succ = Fin.last L := Fin.ext (by have := l.2; simp; omega)
    rw [suffixChain_def, suffixChainBwd_def, hlast, weightChainFwd_self, weightChainBwd_self,
      Matrix.mul_one, pow_zero]
  | succ d ih =>
    let l' : Fin L := ⟨l.1 + 1, by omega⟩
    have hsuf : W.suffixChain l = W.suffixChain l' * W.weights l' := by
      simpa using W.suffixChain_eq_submatrix_of_succ_eq_castSucc (k' := l') (Fin.ext rfl)
    have hbwd : W.suffixChainBwd l = (W.weights l')ᵀ * W.suffixChainBwd l' := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hsuf
    calc W.suffixChainBwd l * W.suffixChain l
        = (W.weights l')ᵀ * (W.suffixChainBwd l' * W.suffixChain l') * W.weights l' := by
          rw [hsuf, hbwd]; simp [Matrix.mul_assoc]
      _ = (W.weights l')ᵀ * (W.weights l' * (W.weights l')ᵀ) ^ d * W.weights l' := by
          rw [ih l' (by dsimp [l']; omega)]
      _ = ((W.weights l')ᵀ * W.weights l') ^ (d + 1) := transpose_mul_pow_mul_transpose _ d
      _ = (W.weights l * (W.weights l)ᵀ) ^ (d + 1) := by
          rw [(W.isBalanced_square_iff).mp hbal l l' rfl]

/-- Square-network flow factor $B_l = ((W^l)^\top W^l)^{L-1-l} W^{l-1:1} \Sigma_{xx} W^{1:l-1}$. -/
def layerFlowFactor {L m : ℕ} (W : DeepLinearNet L (fun _ ↦ m))
    (Sxx : Matrix (Fin m) (Fin m) ℝ) (l : Fin L) : Matrix (Fin m) (Fin m) ℝ :=
  ((W.weights l)ᵀ * W.weights l) ^ (L - 1 - l.1) * W.prefixChain l * Sxx * W.prefixChainBwd l

/-- Definitional expansion of `DeepLinearNet.layerFlowFactor`. -/
theorem layerFlowFactor_def {L m : ℕ} (W : DeepLinearNet L (fun _ ↦ m))
    (Sxx : Matrix (Fin m) (Fin m) ℝ) (l : Fin L) : W.layerFlowFactor Sxx l =
      ((W.weights l)ᵀ * W.weights l) ^ (L - 1 - l.1) *
        W.prefixChain l * Sxx * W.prefixChainBwd l := rfl

/-- Left-Gram power factorization of `expectedGradLayer Sxx 0 l` on balanced square networks. -/
theorem expectedGradLayer_zero_eq_pow_mul {L m : ℕ} (W : DeepLinearNet L (fun _ ↦ m))
    (hbal : W.IsBalanced) (Sxx : Matrix (Fin m) (Fin m) ℝ) (l : Fin L) :
    W.expectedGradLayer Sxx 0 l = (W.weights l * (W.weights l)ᵀ) ^ (L - 1 - l.1) * W.weights l *
        W.prefixChain l * Sxx * W.prefixChainBwd l := by
  rw [expectedGradLayer_def, residualCovariance_def, sub_zero, W.endToEndMatrix_eq_mul_layer l,
    ← W.suffixChainBwd_mul_suffixChain_eq_pow hbal l]; simp [Matrix.mul_assoc]

/-- Right-factored linear form `W.expectedGradLayer Sxx 0 l = W.weights l * B_l`. -/
theorem expectedGradLayer_zero_eq_weights_mul_layerFlowFactor {L m : ℕ}
    (W : DeepLinearNet L (fun _ ↦ m)) (hbal : W.IsBalanced)
    (Sxx : Matrix (Fin m) (Fin m) ℝ) (l : Fin L) :
    W.expectedGradLayer Sxx 0 l = W.weights l * W.layerFlowFactor Sxx l := by
  rw [W.expectedGradLayer_zero_eq_pow_mul hbal Sxx l, pow_mul_transpose_mul_self_eq,
    layerFlowFactor_def]; simp [Matrix.mul_assoc]
end DeepLinearNet

/-! ### 3. Jacobi's determinant formula, exponential solution, and weight rank invariance -/

section JacobiFormula
open scoped Matrix.Norms.Operator
/-- **Jacobi's determinant derivative formula**, valid at singular and invertible matrices alike. -/
theorem hasDerivAt_det_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ}
    (hA : ∀ i j : n, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    HasDerivAt (fun s ↦ (A s).det) (Matrix.trace ((A t).adjugate * A')) t := by
  let rowsToMat : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
        Matrix.coe_ofLinearEquiv, id_eq] using
        (continuous_id : Continuous (fun M : n → n → ℝ ↦ M)).matrixOf }
  have hpi : HasDerivAt (fun s : ℝ ↦ fun i j : n ↦ A s i j) (fun i j : n ↦ A' i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hA i j
  have hdetF := (Matrix.differentiable_det (A t)).hasFDerivAt.comp
    (fun i j ↦ A t i j) rowsToMat.hasFDerivAt
  have hval : ((fderiv ℝ Matrix.det (A t)).comp rowsToMat) (fun i j ↦ A' i j) =
      Matrix.trace ((A t).adjugate * A') := Matrix.fderiv_det_apply_adjugate (A t) A'
  exact hval ▸ hdetF.comp_hasDerivAt t hpi

/-- Within-set form of **Jacobi's determinant derivative formula** on any subset `S : Set ℝ`. -/
theorem hasDerivWithinAt_det_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {S : Set ℝ} {t : ℝ}
    (hA : ∀ i j : n, HasDerivWithinAt (fun s ↦ A s i j) (A' i j) S t) :
    HasDerivWithinAt (fun s ↦ (A s).det) (Matrix.trace ((A t).adjugate * A')) S t := by
  let rowsToMat : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
        Matrix.coe_ofLinearEquiv, id_eq] using
        (continuous_id : Continuous (fun M : n → n → ℝ ↦ M)).matrixOf }
  have hpi : HasDerivWithinAt (fun s : ℝ ↦ fun i j : n ↦ A s i j) (fun i j : n ↦ A' i j) S t :=
    hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ hA i j
  have hdetF := (Matrix.differentiable_det (A t)).hasFDerivAt.comp
    (fun i j ↦ A t i j) rowsToMat.hasFDerivAt
  have hval : ((fderiv ℝ Matrix.det (A t)).comp rowsToMat) (fun i j ↦ A' i j) =
      Matrix.trace ((A t).adjugate * A') := Matrix.fderiv_det_apply_adjugate (A t) A'
  exact hval ▸ hdetF.comp_hasDerivWithinAt t hpi
end JacobiFormula

/-- Adjugate identities `A * A.adjugate = A.det • 1` and `A.adjugate * A = A.det • 1`. -/
theorem mul_adjugate_and_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A * A.adjugate = A.det • 1 ∧ A.adjugate * A = A.det • 1 :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

private lemma continuous_weightChainFwd {L : ℕ} {M : Fin (L + 1) → ℕ} {α : Type*}
    [TopologicalSpace α] {Wt : α → DeepLinearNet L M}
    (hw : ∀ k : Fin L, Continuous (fun a ↦ (Wt a).weights k)) (j i : Fin (L + 1)) (hij : i ≤ j) :
    Continuous (fun a ↦ (Wt a).weightChainFwd j i hij) := by
  rcases j with ⟨b, hb⟩; induction b with
  | zero =>
    have hi : i = ⟨0, hb⟩ := le_antisymm hij (Fin.zero_le i); subst hi
    rw [show (fun a ↦ (Wt a).weightChainFwd ⟨0, hb⟩ ⟨0, hb⟩ hij) = fun _ ↦ 1 by
      ext a : 1; exact (Wt a).weightChainFwd_self _ hij]; exact continuous_const
  | succ b ih =>
    let l : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    rcases eq_or_lt_of_le hij with rfl | hilt
    · rw [show (fun a ↦ (Wt a).weightChainFwd ⟨b + 1, hb⟩ ⟨b + 1, hb⟩ hij) = fun _ ↦ 1 by
        ext a : 1; exact (Wt a).weightChainFwd_self _ hij]; exact continuous_const
    · have hile : i ≤ l.castSucc := Nat.le_of_lt_succ hilt
      change Continuous (fun a ↦ (Wt a).weightChainFwd l.succ i hij)
      rw [show (fun a ↦ (Wt a).weightChainFwd l.succ i hij) =
          fun a ↦ (Wt a).weights l * (Wt a).weightChainFwd l.castSucc i hile by
        ext a : 1; exact DeepLinearNet.weightChainFwd_succ_left (Wt a) l hile]
      exact (hw l).matrix_mul (ih l.castSucc.2 hile)

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma eq_zero_of_hasDerivWithinAt_mulVec {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Ici 0)) {u : ℝ → Fin m → ℝ}
    (hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (A s *ᵥ u s) (Ici 0) s)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h1 : u t₁ = 0) : u t₂ = 0 := by
  have hsub : Icc (min t₁ t₂) (max t₁ t₂) ⊆ Ici 0 := fun s hs ↦ (le_min ht₁ ht₂).trans hs.1
  let g : ℝ → ℝ := fun s ↦ ∑ i : Fin m, ∑ j : Fin m, |A (max s 0) i j|
  have hA_ext : Continuous (fun s : ℝ ↦ A (max s 0)) :=
    hA.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hg_cont : Continuous g := continuous_finset_sum_real _ fun i _ ↦
    continuous_finset_sum_real _ fun j _ ↦
      continuous_abs.comp ((continuous_apply_apply i j).comp hA_ext)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min t₁ t₂) (b := max t₁ t₂)).bddAbove_image
    hg_cont.continuousOn
  have hbound : ∀ s ∈ Icc (min t₁ t₂) (max t₁ t₂), ‖A s *ᵥ u s‖ ≤ max K 0 * ‖u s‖ + 0 :=
    fun s hs ↦ by
      have hs0 : max s 0 = s := max_eq_left (hsub hs)
      rw [add_zero, pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right K 0) (norm_nonneg _))]
      intro i
      calc ‖(A s *ᵥ u s) i‖ = |∑ j : Fin m, A s i j * u s j| := Real.norm_eq_abs _
        _ ≤ ∑ j : Fin m, |A s i j| * ‖u s‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, ← Real.norm_eq_abs (u s j)]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u s) j) (abs_nonneg _))
        _ = (∑ j : Fin m, |A s i j|) * ‖u s‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ g s * ‖u s‖ := by
            have hle : (∑ j : Fin m, |A s i j|) ≤ g s := by
              dsimp [g]; rw [hs0]
              exact Finset.single_le_sum (f := fun r : Fin m ↦ ∑ j : Fin m, |A s r j|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ ≤ max K 0 * ‖u s‖ := mul_le_mul_of_nonneg_right
            ((hK (mem_image_of_mem g hs)).trans (le_max_left K 0)) (norm_nonneg _)
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0)
    ⟨min_le_left t₁ t₂, le_max_left t₁ t₂⟩ (fun s hs ↦ (hu s (hsub hs)).mono hsub) (by simp [h1])
    hbound t₂ ⟨min_le_right t₁ t₂, le_max_right t₁ t₂⟩
  rw [gronwallBound_ε0_δ0] at hg; exact norm_le_zero_iff.mp hg

section SquareBalancedFlow
variable {L m : ℕ} {η : ℝ} {Sxx : Matrix (Fin m) (Fin m) ℝ} {Wt : ℝ → DeepLinearNet L (fun _ ↦ m)}

private lemma continuous_layerFlowFactor_max_zero
    (hflow : IsGradientFlow η Sxx 0 Wt) (l : Fin L) :
    Continuous (fun s : ℝ ↦ (Wt (max s 0)).layerFlowFactor Sxx l) := by
  have hw_on : ∀ k : Fin L, ContinuousOn (fun s ↦ (Wt s).weights k) (Ici 0) := fun k ↦
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j s hs ↦
      (hflow k s hs i j).continuousWithinAt
  have hw : ∀ k : Fin L, Continuous (fun s : ℝ ↦ (Wt (max s 0)).weights k) := fun k ↦
    (hw_on k).comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hgram := (((hw l).matrix_transpose).matrix_mul (hw l)).pow (L - 1 - l.1)
  have hpref := continuous_weightChainFwd (Wt := fun s : ℝ ↦ Wt (max s 0))
    hw l.castSucc 0 (Fin.zero_le _)
  exact ((hgram.matrix_mul hpref).matrix_mul
    (continuous_const (y := Sxx))).matrix_mul hpref.matrix_transpose

/-- **Determinant ODE along balanced square gradient flow** (`Syx = 0`, $t \ge 0$). -/
theorem hasDerivWithinAt_det_weights_of_isGradientFlow (hflow : IsGradientFlow η Sxx 0 Wt)
    (hbal : (Wt 0).IsBalanced) (l : Fin L) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ((Wt s).weights l).det)
      (-η * ((Wt t).weights l).det * ((Wt t).layerFlowFactor Sxx l).trace) (Ici 0) t := by
  have hdet := hasDerivWithinAt_det_eq_trace_adjugate_mul (fun i j ↦ hflow l t ht i j)
  have hbalt : (Wt t).IsBalanced := isBalanced_of_isGradientFlow hflow hbal ht
  convert hdet using 1
  rw [(Wt t).expectedGradLayer_zero_eq_weights_mul_layerFlowFactor hbalt Sxx l, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- **Exponential solution of the determinant ODE** on balanced square networks ($t \ge 0$). -/
theorem det_weights_eq_exp_mul_of_isGradientFlow (hflow : IsGradientFlow η Sxx 0 Wt)
    (hbal : (Wt 0).IsBalanced) (l : Fin L) {t : ℝ} (ht : 0 ≤ t) : ((Wt t).weights l).det =
      Real.exp (-η * ∫ s in (0 : ℝ)..t, ((Wt s).layerFlowFactor Sxx l).trace) *
        ((Wt 0).weights l).det := by
  let f_ext : ℝ → ℝ := fun s ↦ ((Wt (max s 0)).layerFlowFactor Sxx l).trace
  have hf_cont : Continuous f_ext :=
    (continuous_layerFlowFactor_max_zero hflow l).matrix_trace
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f_ext u
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (f_ext s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  let g : ℝ → ℝ := fun s ↦ ((Wt s).weights l).det * Real.exp (η * F s)
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
    have hdet := hasDerivWithinAt_det_weights_of_isGradientFlow hflow hbal l hs
    have hexp := ((hF_deriv s).const_mul η).exp.hasDerivWithinAt (s := Ici 0)
    have hf_eq : f_ext s = ((Wt s).layerFlowFactor Sxx l).trace := by
      dsimp [f_ext]; rw [max_eq_left hs]
    convert hdet.mul hexp using 1
    rw [hf_eq]; ring
  have hconst : g t = g 0 := eq_at_zero_of_hasDerivWithinAt_zero_Ici hg ht
  rw [show g 0 = ((Wt 0).weights l).det by simp [g, F]] at hconst
  have hF_eq : F t = ∫ s in (0 : ℝ)..t, ((Wt s).layerFlowFactor Sxx l).trace :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; dsimp [f_ext]; rw [max_eq_left hs.1]
  calc ((Wt t).weights l).det = g t * Real.exp (-η * F t) := by
        dsimp [g]; rw [mul_assoc, ← Real.exp_add]
        rw [show η * F t + -η * F t = 0 by ring, Real.exp_zero, mul_one]
    _ = Real.exp (-η * ∫ s in (0 : ℝ)..t, ((Wt s).layerFlowFactor Sxx l).trace) *
          ((Wt 0).weights l).det := by rw [hconst, hF_eq, mul_comm]

/-- Nonvanishing of `det (W^l_t)` is invariant across all forward training times $t \ge 0$. -/
theorem det_weights_ne_zero_iff_of_isGradientFlow (hflow : IsGradientFlow η Sxx 0 Wt)
    (hbal : (Wt 0).IsBalanced) (l : Fin L) {t : ℝ} (ht : 0 ≤ t) :
    ((Wt t).weights l).det ≠ 0 ↔ ((Wt 0).weights l).det ≠ 0 := by
  simp [det_weights_eq_exp_mul_of_isGradientFlow hflow hbal l ht, Real.exp_ne_zero]

/-- **Weight-matrix rank invariance under balanced square gradient flow** (`Syx = 0`), valid for
all layers `l`, all forward training times $t \ge 0$, and all initial ranks. -/
theorem rank_weights_eq_of_isGradientFlow (hflow : IsGradientFlow η Sxx 0 Wt)
    (hbal : (Wt 0).IsBalanced) (l : Fin L) {t : ℝ} (ht : 0 ≤ t) :
    ((Wt t).weights l).rank = ((Wt 0).weights l).rank := by
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ (-η • (Wt s).layerFlowFactor Sxx l)ᵀ
  have hA : ContinuousOn A (Ici 0) := by
    have hcont : Continuous (fun s : ℝ ↦ (-η • (Wt (max s 0)).layerFlowFactor Sxx l)ᵀ) :=
      ((continuous_const (y := -η)).smul
        (continuous_layerFlowFactor_max_zero hflow l)).matrix_transpose
    exact hcont.continuousOn.congr fun s hs ↦ by dsimp [A]; rw [max_eq_left hs]
  have hker : LinearMap.ker ((Wt t).weights l)ᵀ.mulVecLin =
      LinearMap.ker ((Wt 0).weights l)ᵀ.mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply]
    let u : ℝ → Fin m → ℝ := fun s ↦ ((Wt s).weights l)ᵀ *ᵥ v
    have hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (A s *ᵥ u s) (Ici 0) s := fun s hs ↦ by
      have hbals : (Wt s).IsBalanced := isBalanced_of_isGradientFlow hflow hbal hs
      have hgrad := (Wt s).expectedGradLayer_zero_eq_weights_mul_layerFlowFactor hbals Sxx l
      refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
      have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
        (hflow l s hs i j).mul_const (v i)
      convert hsum using 1
      · ext r; simp [u, Matrix.mulVec, dotProduct]
      · rw [show -η • (Wt s).expectedGradLayer Sxx 0 l =
            (Wt s).weights l * (-η • (Wt s).layerFlowFactor Sxx l) by rw [hgrad, Matrix.mul_smul]]
        simp only [A, u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact ⟨eq_zero_of_hasDerivWithinAt_mulVec hA hu ht le_rfl,
      eq_zero_of_hasDerivWithinAt_mulVec hA hu le_rfl ht⟩
  rw [← Matrix.rank_transpose ((Wt t).weights l), ← Matrix.rank_transpose ((Wt 0).weights l)]
  exact rank_eq_of_ker_mulVecLin_eq hker
end SquareBalancedFlow

/-- **Dataset-level weight rank invariance** along `IsGradientFlow` with empirical covariances
for all $t \ge 0$. -/
theorem rank_weights_eq_of_isGradientFlow_empirical {L N m : ℕ} {η : ℝ}
    {x : Fin N → Fin m → ℝ} {y : Fin N → Fin m → ℝ} {Wt : ℝ → DeepLinearNet L (fun _ ↦ m)}
    (hy : IsBinaryLabel y) (hc : HasCenteredClasses x y) (hbal : (Wt 0).IsBalanced)
    (hflow : IsGradientFlow η (empiricalInputCov x) (empiricalCrossCov x y) Wt)
    (l : Fin L) {t : ℝ} (ht : 0 ≤ t) : ((Wt t).weights l).rank = ((Wt 0).weights l).rank := by
  rw [empiricalCrossCov_eq_zero hy hc] at hflow
  exact rank_weights_eq_of_isGradientFlow hflow hbal l ht

/-- **Dataset-level weight rank invariance** consuming normalized class-mean centering (`0 < N`)
for all $t \ge 0$. -/
theorem rank_weights_eq_of_mean_eq_zero {L N m : ℕ} (hN : 0 < N) {η : ℝ}
    {x : Fin N → Fin m → ℝ} {y : Fin N → Fin m → ℝ} {Wt : ℝ → DeepLinearNet L (fun _ ↦ m)}
    (hy : IsBinaryLabel y)
    (hcenter : ∀ c : Fin m, (1 / (N : ℝ)) • ∑ i ∈ Finset.univ.filter (fun i ↦ y i c = 1), x i = 0)
    (hbal : (Wt 0).IsBalanced)
    (hflow : IsGradientFlow η (empiricalInputCov x) (empiricalCrossCov x y) Wt)
    (l : Fin L) {t : ℝ} (ht : 0 ≤ t) : ((Wt t).weights l).rank = ((Wt 0).weights l).rank :=
  rank_weights_eq_of_isGradientFlow_empirical hy
    ((hasCenteredClasses_iff_mean_eq_zero hN x y).mpr hcenter) hbal hflow l ht

/-- One-hot class indicator matrix `y_{ic} = 1{label i = c}`. -/
def oneHotLabel {N K : ℕ} (label : Fin N → Fin K) : Fin N → Fin K → ℝ :=
  fun i c ↦ if label i = c then 1 else 0

/-- Every one-hot class matrix satisfies `IsBinaryLabel`. -/
theorem isBinaryLabel_oneHotLabel {N K : ℕ} (label : Fin N → Fin K) :
    IsBinaryLabel (oneHotLabel label) := fun i c ↦ by
  by_cases h : label i = c <;> simp [oneHotLabel, h]

/-- **Dataset-level weight rank invariance** for one-hot class assignments `label : Fin N → Fin m`
with class-centered inputs $\sum_{i : \mathrm{label}(i) = c} x_i = 0$. -/
theorem rank_weights_eq_of_oneHotCenteredClasses {L N m : ℕ} {η : ℝ}
    {x : Fin N → Fin m → ℝ} {label : Fin N → Fin m} {Wt : ℝ → DeepLinearNet L (fun _ ↦ m)}
    (hc : ∀ c : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ label i = c), x i = 0)
    (hbal : (Wt 0).IsBalanced)
    (hflow : IsGradientFlow η (empiricalInputCov x) (empiricalCrossCov x (oneHotLabel label)) Wt)
    (l : Fin L) {t : ℝ} (ht : 0 ≤ t) : ((Wt t).weights l).rank = ((Wt 0).weights l).rank := by
  have hc' : HasCenteredClasses x (oneHotLabel label) := fun c ↦ by
    have hf : Finset.univ.filter (fun i : Fin N ↦ oneHotLabel label i c = 1) =
        Finset.univ.filter (fun i : Fin N ↦ label i = c) := by
      ext i; simp [oneHotLabel]
    rw [hf]; exact hc c
  exact rank_weights_eq_of_isGradientFlow_empirical (isBinaryLabel_oneHotLabel label) hc'
    hbal hflow l ht

/-- Canonical $4$-sample $2$-dimensional centered input dataset. -/
def canonicalCenteredInputs : Fin 4 → Fin 2 → ℝ := fun i j ↦
  match i.1, j.1 with | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0

/-- Canonical $4$-sample $2$-class binary `{0, 1}` label matrix. -/
def canonicalBinaryLabels : Fin 4 → Fin 2 → ℝ := fun i c ↦
  match i.1, c.1 with | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 1 => 1 | _, _ => 0

/-- Canonical non-constant balanced gradient-flow trajectory $W_t^l = (1 + t)^{-1/2} I_2$. -/
noncomputable def canonicalBalancedFlow : ℝ → DeepLinearNet 2 (fun _ ↦ 2) :=
  fun t ↦ ⟨fun _ ↦ (Real.sqrt (1 + t))⁻¹ • 1⟩

/-- Direct witness that `canonicalBinaryLabels` satisfies `IsBinaryLabel`. -/
theorem isBinaryLabel_canonical : IsBinaryLabel canonicalBinaryLabels := by
  intro ⟨i, hi⟩ ⟨c, hc⟩; interval_cases i <;> interval_cases c <;> simp [canonicalBinaryLabels]

/-- Direct witness that `canonicalCenteredInputs` and `canonicalBinaryLabels` satisfy
`HasCenteredClasses`. -/
theorem hasCenteredClasses_canonical :
    HasCenteredClasses canonicalCenteredInputs canonicalBinaryLabels := by
  intro ⟨c, hc⟩; ext ⟨j, hj⟩; rw [Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_four]
  interval_cases c <;> interval_cases j <;> norm_num [canonicalCenteredInputs,
    canonicalBinaryLabels]

/-- Direct witness that `canonicalBalancedFlow` satisfies `IsGradientFlow`. -/
theorem isGradientFlow_canonical :
    IsGradientFlow 1 (empiricalInputCov canonicalCenteredInputs)
      (empiricalCrossCov canonicalCenteredInputs canonicalBinaryLabels) canonicalBalancedFlow := by
  have hcov : empiricalInputCov canonicalCenteredInputs =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; rw [empiricalInputCov_apply, Fin.sum_univ_four]
    interval_cases a <;> interval_cases b <;> norm_num [canonicalCenteredInputs]
  intro l t (ht : 0 ≤ t) i j
  rw [hcov, empiricalCrossCov_eq_zero isBinaryLabel_canonical hasCenteredClasses_canonical]
  have ht1 : 0 < 1 + t := by linarith
  have hs_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr ht1
  let φ : ℝ → ℝ := fun s ↦ (Real.sqrt (1 + s))⁻¹
  have hgrad : ∀ m : Fin 2,
      (canonicalBalancedFlow t).expectedGradLayer ((1 / 2 : ℝ) • 1) 0 m =
        (φ t ^ 3 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun m ↦ by
    have hbalt : (canonicalBalancedFlow t).IsBalanced := by
      rw [DeepLinearNet.isBalanced_square_iff]; intro _ _ _; simp [canonicalBalancedFlow]
    rw [(canonicalBalancedFlow t).expectedGradLayer_zero_eq_pow_mul hbalt]
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl
    · have hp : (canonicalBalancedFlow t).prefixChain 0 = 1 :=
        (canonicalBalancedFlow t).weightChainFwd_self 0 le_rfl
      have hpb : (canonicalBalancedFlow t).prefixChainBwd 0 = 1 :=
        (canonicalBalancedFlow t).weightChainBwd_self 0 le_rfl
      rw [hp, hpb]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [canonicalBalancedFlow, φ] <;> ring
    · have hp : (canonicalBalancedFlow t).prefixChain 1 = φ t • 1 :=
        (canonicalBalancedFlow t).weightChainFwd_single 0
      have hpb : (canonicalBalancedFlow t).prefixChainBwd 1 = φ t • 1 := by
        rw [← DeepLinearNet.transpose_prefixChain, hp]; simp
      rw [hp, hpb]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [canonicalBalancedFlow, φ] <;> ring
  rw [hgrad l]
  by_cases hij : i = j
  · subst hij
    have hφ_deriv : HasDerivAt φ (-(φ t ^ 3 / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 := (h1.sqrt ht1.ne').inv hs_pos.ne'
      refine h2.congr_deriv ?_
      have hs_ne : Real.sqrt (1 + t) ≠ 0 := hs_pos.ne'
      dsimp [φ]; field_simp [hs_ne]
    simpa [canonicalBalancedFlow, φ] using hφ_deriv.hasDerivWithinAt (s := Ici 0)
  · simpa [canonicalBalancedFlow, hij] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)

/-- **Joint intended-domain non-vacuity witness** on a $2$-layer width-$2$ deep linear network with
$N = 4$ binary-labeled centered samples, positive learning rate $\eta = 1 > 0$, positive-definite
input covariance $\Sigma_{xx} = \frac{1}{2} I_2$, balanced full-rank initialization $W_0^l = I_2$,
and explicit non-constant forward gradient-flow trajectory $W_t^l = (1 + t)^{-1/2} I_2$ on
$[0, \infty)$. -/
theorem exists_nondegenerate_balanced_centered_dataset :
    ∃ (x : Fin 4 → Fin 2 → ℝ) (y : Fin 4 → Fin 2 → ℝ) (η : ℝ)
      (Wt : ℝ → DeepLinearNet 2 (fun _ ↦ 2)),
      0 < η ∧
      IsBinaryLabel y ∧ HasCenteredClasses x y ∧ (empiricalInputCov x).PosDef ∧
      (Wt 0).IsBalanced ∧ (∀ l : Fin 2, ((Wt 0).weights l).rank = 2) ∧
      IsGradientFlow η (empiricalInputCov x) (empiricalCrossCov x y) Wt ∧
      Wt 1 ≠ Wt 0 ∧
      ∀ (l : Fin 2) {t : ℝ}, 0 ≤ t → ((Wt t).weights l).rank = 2 := by
  let x : Fin 4 → Fin 2 → ℝ := fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  let y : Fin 4 → Fin 2 → ℝ := fun i c ↦
    match i.1, c.1 with | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 1 => 1 | _, _ => 0
  let φ : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t))⁻¹
  let Wt : ℝ → DeepLinearNet 2 (fun _ ↦ 2) := fun t ↦ ⟨fun _ ↦ φ t • 1⟩
  have hy : IsBinaryLabel y := by
    intro ⟨i, hi⟩ ⟨c, hc⟩; interval_cases i <;> interval_cases c <;> simp [y]
  have hc : HasCenteredClasses x y := by
    intro ⟨c, hc⟩; ext ⟨j, hj⟩; rw [Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_four]
    interval_cases c <;> interval_cases j <;> norm_num [x, y]
  have hcov : empiricalInputCov x = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; rw [empiricalInputCov_apply, Fin.sum_univ_four]
    interval_cases a <;> interval_cases b <;> norm_num [x]
  have hpos : (empiricalInputCov x).PosDef := by
    have hdiag : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hcov, hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hWt0 : Wt 0 = ⟨fun _ ↦ 1⟩ := by ext l i j; simp [Wt, φ]
  have hbal : (Wt 0).IsBalanced := by rw [hWt0, DeepLinearNet.isBalanced_square_iff]; simp
  have hrk0 : ∀ l : Fin 2, ((Wt 0).weights l).rank = 2 := fun l ↦ by rw [hWt0]; simp
  have hflow : IsGradientFlow 1 (empiricalInputCov x) (empiricalCrossCov x y) Wt := by
    intro l t (ht : 0 ≤ t) i j
    rw [hcov, empiricalCrossCov_eq_zero hy hc]
    have ht1 : 0 < 1 + t := by linarith
    have hs_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr ht1
    have hgrad : ∀ m : Fin 2, (Wt t).expectedGradLayer ((1 / 2 : ℝ) • 1) 0 m =
        (φ t ^ 3 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun m ↦ by
      have hbalt : (Wt t).IsBalanced := by
        rw [DeepLinearNet.isBalanced_square_iff]; intro _ _ _; simp [Wt]
      rw [(Wt t).expectedGradLayer_zero_eq_pow_mul hbalt]
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1) with rfl | rfl
      · have hp : (Wt t).prefixChain 0 = 1 := (Wt t).weightChainFwd_self 0 le_rfl
        have hpb : (Wt t).prefixChainBwd 0 = 1 := (Wt t).weightChainBwd_self 0 le_rfl
        rw [hp, hpb]; ext a b; fin_cases a <;> fin_cases b <;> simp [Wt] <;> ring
      · have hp : (Wt t).prefixChain 1 = φ t • 1 := (Wt t).weightChainFwd_single 0
        have hpb : (Wt t).prefixChainBwd 1 = φ t • 1 := by
          rw [← DeepLinearNet.transpose_prefixChain, hp]; simp
        rw [hp, hpb]; ext a b; fin_cases a <;> fin_cases b <;> simp [Wt] <;> ring
    rw [hgrad l]
    by_cases hij : i = j
    · subst hij
      have hφ_deriv : HasDerivAt φ (-(φ t ^ 3 / 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have h2 := (h1.sqrt ht1.ne').inv hs_pos.ne'
        refine h2.congr_deriv ?_
        have hs_ne : Real.sqrt (1 + t) ≠ 0 := hs_pos.ne'
        dsimp [φ]; field_simp [hs_ne]
      simpa [Wt] using hφ_deriv.hasDerivWithinAt (s := Ici 0)
    · simpa [Wt, hij] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  have hne : Wt 1 ≠ Wt 0 := fun h ↦ by
    have h00 : (Wt 1).weights 0 0 0 = (Wt 0).weights 0 0 0 := by rw [h]
    simp only [Wt, φ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, add_zero,
      Real.sqrt_one, inv_one] at h00
    have hsq2 : Real.sqrt (1 + 1) = 1 := inv_eq_one.mp h00
    have h2 : (2 : ℝ) = 1 := by
      calc (2 : ℝ) = Real.sqrt (1 + 1) ^ 2 := by norm_num [Real.sq_sqrt]
        _ = 1 := by rw [hsq2]; norm_num
    norm_num at h2
  refine ⟨x, y, 1, Wt, zero_lt_one, hy, hc, hpos, hbal, hrk0, hflow, hne, fun l {t} ht ↦ ?_⟩
  rw [rank_weights_eq_of_isGradientFlow_empirical hy hc hbal hflow l ht, hrk0 l]

/-! ### 4. Convergence collapse of the loss Hessian onto the outer-product Hessian -/

namespace DeepLinearNet
variable {L : ℕ} {M : Fin (L + 1) → ℕ}
@[simp, grind =] theorem transFunctionalHessian_apply (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (p : ParamIdx L M) (q : TransParamIdx L M) :
    W.transFunctionalHessian Ω p q = W.transFunctionalHessianBlock Ω p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem functionalHessian_apply (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (p q : ParamIdx L M) :
    W.functionalHessian Ω p q = W.functionalHessianBlock Ω p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem transFunctionalHessianBlock_zero (W : DeepLinearNet L M) (k l : Fin L) :
    W.transFunctionalHessianBlock 0 k l = 0 := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp [transFunctionalHessianBlock_of_lt W 0 hkl]
  · simp
  · simp [transFunctionalHessianBlock_of_gt W 0 hlk]
@[simp, grind =] theorem transFunctionalHessian_zero (W : DeepLinearNet L M) :
    W.transFunctionalHessian 0 = 0 := by ext p q; simp
@[simp, grind =] theorem functionalHessianBlock_zero (W : DeepLinearNet L M) (k l : Fin L) :
    W.functionalHessianBlock 0 k l = 0 := by simp [functionalHessianBlock_def]
@[simp, grind =] theorem functionalHessian_zero (W : DeepLinearNet L M) :
    W.functionalHessian 0 = 0 := by ext p q; simp

/-- At zero residual covariance $\Omega = 0$, the functional Hessian has rank $0$. -/
theorem rank_functionalHessian_zero (W : DeepLinearNet L M) :
    (W.functionalHessian 0).rank = 0 := by simp

@[simp, grind =] theorem lossHessianBlock_zero (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (k l : Fin L) :
    W.lossHessianBlock Sxx 0 k l = W.outerHessianBlock Sxx k l := by simp [lossHessianBlock_def]
@[simp, grind =] theorem lossHessian_zero (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) : W.lossHessian Sxx 0 = W.outerHessian Sxx := by
  simp [lossHessian_def]

/-- At zero residual covariance $\Omega = 0$, the loss Hessian has the same rank as $H_o$. -/
theorem rank_lossHessian_zero (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.lossHessian Sxx 0).rank = (W.outerHessian Sxx).rank := by simp
end DeepLinearNet

private lemma tendsto_sum_zero {ι α : Type*} {fl : Filter ι} (s : Finset α) {f : α → ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) fl (nhds 0)) : Tendsto (fun t ↦ ∑ a ∈ s, f a t) fl (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]; have h0 : (0 : ℝ) + 0 = 0 := add_zero 0
    exact h0 ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_mul_zero_of_bdd {ι : Type*} {fl : Filter ι} {c z : ι → ℝ}
    (hc : ∃ B : ℝ, ∀ t, |c t| ≤ B) (hz : Tendsto z fl (nhds 0)) :
    Tendsto (fun t ↦ c t * z t) fl (nhds 0) := by
  obtain ⟨B, hB⟩ := hc
  have hub : Tendsto (fun t ↦ max B 0 * ‖z t‖) fl (nhds (max B 0 * 0)) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hz).const_mul (max B 0)
  rw [mul_zero] at hub
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hub)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB t).trans (le_max_left B 0)) (abs_nonneg _)

/-- **Asymptotic vanishing of $H_f$ along any bounded-weight trajectory** as `Ωt → 0`. -/
theorem tendsto_functionalHessian_zero_of_isBounded {L : ℕ} {M : Fin (L + 1) → ℕ} {ι : Type*}
    {fl : Filter ι} {Wt : ι → DeepLinearNet L M}
    {Ωt : ι → Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ}
    (hW : ∃ C : ℝ, ∀ t l i j, |(Wt t).weights l i j| ≤ C) (hΩ : Tendsto Ωt fl (nhds 0)) :
    Tendsto (fun t ↦ (Wt t).functionalHessian (Ωt t)) fl (nhds 0) := by
  obtain ⟨C, hC⟩ := hW
  let Box : Set (∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Icc (-|C|) |C|
  have hK : IsCompact Box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ t : ι, (Wt t).weights ∈ Box := fun t l _ i _ j _ ↦
    abs_le.mp ((hC t l i j).trans (le_abs_self C))
  have hbnd : ∀ {f : (∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) → ℝ},
      Continuous f → ∃ B : ℝ, ∀ t : ι, |f (Wt t).weights| ≤ B := fun hf ↦ by
    obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_abs.comp hf).continuousOn
    exact ⟨B, fun t ↦ hB (mem_image_of_mem _ (hmem t))⟩
  have hch : ∀ (j i : Fin (L + 1)) (hij : i ≤ j) (r : Fin (M j)) (c : Fin (M i)),
      Continuous (fun w : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ ↦
        (DeepLinearNet.mk w).weightChainFwd j i hij r c) := fun j i hij r c ↦
    (continuous_apply_apply r c).comp
      (continuous_weightChainFwd (fun m ↦ continuous_apply m) j i hij)
  have hΩ_entry : ∀ a b, Tendsto (fun t ↦ Ωt t a b) fl (nhds 0) := fun a b ↦
    ((continuous_apply_apply a b).tendsto 0).comp hΩ
  refine tendsto_pi_nhds.mpr fun ⟨k, ij⟩ ↦ tendsto_pi_nhds.mpr fun ⟨l, pq⟩ ↦ ?_
  simp only [DeepLinearNet.functionalHessian_apply,
    DeepLinearNet.functionalHessianBlock_eq_submatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
    id_eq, Matrix.zero_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hfun : (fun t ↦ (Wt t).transFunctionalHessianBlock (Ωt t) k l ij pq.swap) = fun t ↦
        ∑ a : Fin (M (Fin.last L)), ∑ b : Fin (M 0),
          ((Wt t).weightChainBwd k.succ l.castSucc hkl ij.1 pq.2 *
            (Wt t).prefixChain k ij.2 b * (Wt t).suffixChain l a pq.1) * Ωt t a b := by
      ext t; simp only [DeepLinearNet.transFunctionalHessianBlock_of_lt _ _ hkl,
        Matrix.kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]; exact tendsto_sum_zero _ fun a _ ↦ tendsto_sum_zero _ fun b _ ↦
      tendsto_mul_zero_of_bdd (hbnd (((hch l.castSucc k.succ hkl pq.2 ij.1).mul
        (hch k.castSucc 0 (Fin.zero_le _) ij.2 b)).mul
        (hch (Fin.last L) l.succ (Fin.le_last _) a pq.1))) (hΩ_entry a b)
  · simpa using tendsto_const_nhds
  · have hfun : (fun t ↦ (Wt t).transFunctionalHessianBlock (Ωt t) k l ij pq.swap) = fun t ↦
        ∑ a : Fin (M (Fin.last L)), ∑ b : Fin (M 0),
          ((Wt t).suffixChainBwd k ij.1 a * (Wt t).prefixChainBwd l b pq.2 *
            (Wt t).weightChainFwd k.castSucc l.succ hlk ij.2 pq.1) * Ωt t a b := by
      ext t; simp only [DeepLinearNet.transFunctionalHessianBlock_of_gt _ _ hlk,
        Matrix.kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]; exact tendsto_sum_zero _ fun a _ ↦ tendsto_sum_zero _ fun b _ ↦
      tendsto_mul_zero_of_bdd (hbnd (((hch (Fin.last L) k.succ (Fin.le_last _) a ij.1).mul
        (hch l.castSucc 0 (Fin.zero_le _) pq.2 b)).mul (hch k.castSucc l.succ hlk ij.2 pq.1)))
        (hΩ_entry a b)

/-- **Asymptotic collapse of $H_{\mathcal{L}}$ onto $H_o$** along any bounded-weight trajectory
with `Ωt → 0`: `(Wt t).lossHessian Sxx (Ωt t) - (Wt t).outerHessian Sxx → 0`. -/
theorem tendsto_lossHessian_sub_outerHessian_zero_of_isBounded {L : ℕ} {M : Fin (L + 1) → ℕ}
    {ι : Type*} {fl : Filter ι} {Wt : ι → DeepLinearNet L M}
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    {Ωt : ι → Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ}
    (hW : ∃ C : ℝ, ∀ t l i j, |(Wt t).weights l i j| ≤ C) (hΩ : Tendsto Ωt fl (nhds 0)) :
    Tendsto (fun t ↦ (Wt t).lossHessian Sxx (Ωt t) - (Wt t).outerHessian Sxx) fl (nhds 0) := by
  simpa [DeepLinearNet.lossHessian_def] using tendsto_functionalHessian_zero_of_isBounded hW hΩ

namespace DeepLinearNet
variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- At fixed weights `W`, `Ωt → 0` implies `W.functionalHessian (Ωt t) → 0`. -/
theorem tendsto_functionalHessian_zero {ι : Type*} {fl : Filter ι} (W : DeepLinearNet L M)
    {Ωt : ι → Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ} (hΩ : Tendsto Ωt fl (nhds 0)) :
    Tendsto (fun t ↦ W.functionalHessian (Ωt t)) fl (nhds 0) :=
  tendsto_functionalHessian_zero_of_isBounded (Wt := fun _ ↦ W)
    ⟨∑ p : ParamIdx L M, |W.weights p.1 p.2.1 p.2.2|, fun _ l i j ↦
      Finset.single_le_sum (f := fun p : ParamIdx L M ↦ |W.weights p.1 p.2.1 p.2.2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨l, i, j⟩)⟩ hΩ

/-- At fixed weights `W`, `Ωt → 0` implies `W.lossHessian Sxx (Ωt t) → W.outerHessian Sxx`. -/
theorem tendsto_lossHessian_outerHessian {ι : Type*} {fl : Filter ι} (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    {Ωt : ι → Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ} (hΩ : Tendsto Ωt fl (nhds 0)) :
    Tendsto (fun t ↦ W.lossHessian Sxx (Ωt t)) fl (nhds (W.outerHessian Sxx)) := by
  have h0 : W.outerHessian Sxx + 0 = W.outerHessian Sxx := add_zero _
  exact h0 ▸ tendsto_const_nhds.add (W.tendsto_functionalHessian_zero hΩ)
end DeepLinearNet

/-- **Necessity of trajectory boundedness when weights vary with `t`**: for $L = 3$ and
$M = (1, 1, 1, 1)$, along `Wt n = (n + 1 : ℝ) • 1` and `Ωt n = (n + 1 : ℝ)⁻¹ • 1`, we have
`Ωt n → 0` as `n → ∞`, whereas `(Wt n).functionalHessian (Ωt n)` has constant entry `1` at `(0, 1)`
and thus does not converge to `0`. -/
theorem exists_unbounded_trajectory_functionalHessian_not_tendsto_zero :
    ∃ (Wt : ℕ → DeepLinearNet 3 (fun _ ↦ 1))
      (Ωt : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      Tendsto Ωt atTop (nhds 0) ∧
      ¬ Tendsto (fun n ↦ (Wt n).functionalHessian (Ωt n)) atTop (nhds 0) := by
  let Wt : ℕ → DeepLinearNet 3 (fun _ ↦ 1) := fun n ↦ ⟨fun _ ↦ ((n : ℝ) + 1) • 1⟩
  let Ωt : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ • 1
  have hΩ : Tendsto Ωt atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Ωt] using hinv.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  refine ⟨Wt, Ωt, hΩ, fun hlim ↦ ?_⟩
  let p : ParamIdx 3 (fun _ ↦ 1) := ⟨0, (0, 0)⟩
  let q : ParamIdx 3 (fun _ ↦ 1) := ⟨1, (0, 0)⟩
  have hcoord : Tendsto (fun n : ℕ ↦ (Wt n).functionalHessian (Ωt n) p q) atTop (nhds 0) :=
    ((continuous_apply_apply p q).tendsto 0).comp hlim
  have hconst : ∀ n : ℕ, (Wt n).functionalHessian (Ωt n) p q = 1 := fun n ↦ by
    have h01 : (0 : Fin 3) < (1 : Fin 3) := by decide
    have hbwd : (Wt n).weightChainBwd (0 : Fin 3).succ (1 : Fin 3).castSucc h01 = 1 :=
      (Wt n).weightChainBwd_self (1 : Fin 4) le_rfl
    have hpre : (Wt n).prefixChain (0 : Fin 3) = 1 := (Wt n).weightChainFwd_self 0 le_rfl
    have hsuf : (Wt n).suffixChain (1 : Fin 3) = ((n : ℝ) + 1) • 1 :=
      (Wt n).weightChainFwd_single 2
    simp only [p, q, DeepLinearNet.functionalHessian_apply,
      DeepLinearNet.functionalHessianBlock_eq_submatrix, Matrix.submatrix_apply,
      Equiv.prodComm_apply, id_eq, DeepLinearNet.transFunctionalHessianBlock_of_lt _ _ h01,
      hbwd, hpre, hsuf, Ωt, Matrix.kroneckerMap_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_unique]
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (((n : ℝ) + 1)⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) *
        (((n : ℝ) + 1) * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)) = 1
    have h1_00 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := rfl
    rw [h1_00]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 0) := hcoord.congr hconst
  have h10 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim1 (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h10

end Papers.arxiv_2106_16225
