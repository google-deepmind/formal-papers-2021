module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v1), https://arxiv.org/abs/2103.01499. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01499.NetworkDefs
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multi-Layer Rescaling, Weak Duality, Arbitrary Losses, and Conic Group-Lasso

Rescaling invariances for Batch-Normalized ReLU networks, equivalences between weight-decay and
unit-circle `ℓ₁` / `ℓ_{1,2}`-scaled problems, weak/Fenchel duality, and conic group-lasso duality.
Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`),
lines 411–440, 504–515, 1051–1150, 1390–1410 (`\label{lemma:scaling_overview}`,
`\label{sec:effective_reg}`, `\label{lemma:scaling_twolayer_vector}`, `\label{eq:dual_overview}`,
`\label{eq:twolayer_dual}`, `\label{eq:twolayer_vector_dual}`, `\label{sec:arbitrary_loss}`,
`\label{eq:overview_general_loss}`). See `README.md#formalization-notes` #7 for the
`sec:arbitrary_loss` dual
display counterexample.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499
open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Multi-Layer Rescaling Invariance and Scalar Scaling Equivalence -/
section LayerScaling
variable {n mIn mOut : ℕ}
/-- Default zero-initialized hidden BN layer. -/
instance instInhabitedHiddenBNLayer : Inhabited (HiddenBNLayer mIn mOut) := ⟨⟨0, 0, 0⟩⟩
/-- Empty prefix BN stack (`L = 2`) as canonical inhabitant of `PrefixBNStack d [] d`. -/
instance instInhabitedPrefixBNStackNil {d : ℕ} : Inhabited (PrefixBNStack d [] d) := ⟨.nil⟩
/-- Nonemptiness of a `cons` prefix BN stack from nonemptiness of its tail. -/
instance instNonemptyPrefixBNStackCons {d m₁ mPrev : ℕ} {ms : List ℕ}
    [Nonempty (PrefixBNStack m₁ ms mPrev)] : Nonempty (PrefixBNStack d (m₁ :: ms) mPrev) :=
  ⟨.cons default (Classical.arbitrary _)⟩
/-- Rescale only the linear weight matrix `W ↦ τ • W` of a hidden BN-ReLU layer. -/
def HiddenBNLayer.scaleWeights (τ : ℝ) (L : HiddenBNLayer mIn mOut) : HiddenBNLayer mIn mOut :=
  ⟨τ • L.W, L.γ, L.α⟩
lemma HiddenBNLayer.scaleWeights_def (τ : ℝ) (L : HiddenBNLayer mIn mOut) :
    L.scaleWeights τ = ⟨τ • L.W, L.γ, L.α⟩ := by rfl
/-- Simultaneously rescale `(W, γ, α) ↦ (τ • W, τ • γ, τ • α)` of a hidden BN-ReLU layer. -/
def HiddenBNLayer.scaleAll (τ : ℝ) (L : HiddenBNLayer mIn mOut) : HiddenBNLayer mIn mOut :=
  ⟨τ • L.W, τ • L.γ, τ • L.α⟩
lemma HiddenBNLayer.scaleAll_def (τ : ℝ) (L : HiddenBNLayer mIn mOut) :
    L.scaleAll τ = ⟨τ • L.W, τ • L.γ, τ • L.α⟩ := by rfl
/-- Positive weight rescaling `W ↦ τ • W` leaves a hidden BN-ReLU layer's output invariant. -/
theorem HiddenBNLayer.forward_scaleWeights {τ : ℝ} (hτ : 0 < τ) (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) : (L.scaleWeights τ).forward A = L.forward A := by
  rw [forward_def, forward_def, scaleWeights_def, Matrix.mul_smul, batchNormMat_smul_input hτ]
/-- Positive input rescaling `A ↦ τ • A` leaves a hidden BN-ReLU layer's output invariant. -/
theorem HiddenBNLayer.forward_smul_input {τ : ℝ} (hτ : 0 < τ) (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) : L.forward (τ • A) = L.forward A := by
  rw [forward_def, forward_def, Matrix.smul_mul, batchNormMat_smul_input hτ]
/-- Rescaling all parameters `(W, γ, α)` of `L` by `τ > 0` scales its forward activations by `τ`. -/
theorem HiddenBNLayer.forward_scaleAll {τ : ℝ} (hτ : 0 < τ) (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) : (L.scaleAll τ).forward A = τ • L.forward A := by
  rw [forward_def, forward_def, scaleAll_def, Matrix.mul_smul, batchNormMat_smul_input hτ,
    show batchNormMat (A * L.W) (τ • L.γ) (τ • L.α) = τ • batchNormMat (A * L.W) L.γ L.α by
      ext; rw [batchNormMat_def, batchNormMat_def]
      simp [Pi.smul_apply, smul_eq_mul, batchNormVec_smul_params],
    reluMat_smul_of_nonneg hτ.le]
/-- Rescaling all parameters of `L` by `τ > 0` on `c • A` (`c > 0`) produces `τ • L.forward A`. -/
theorem HiddenBNLayer.forward_scaleAll_smul {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (L : HiddenBNLayer mIn mOut) (A : Matrix (Fin n) (Fin mIn) ℝ) :
    (L.scaleAll τ).forward (c • A) = τ • L.forward A := by
  rw [(L.scaleAll τ).forward_smul_input hc, L.forward_scaleAll hτ]
private lemma regSq_scaleAll_layer (τ : ℝ) (L : HiddenBNLayer mIn mOut) :
    (L.scaleAll τ).regSq = τ ^ 2 * L.regSq := by
  rw [HiddenBNLayer.regSq_def, HiddenBNLayer.regSq_def, HiddenBNLayer.scaleAll_def]
  simp only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (∑ j, (τ ^ 2 * L.γ j ^ 2 + τ ^ 2 * L.α j ^ 2)) = τ ^ 2 * ∑ j, (L.γ j ^ 2 + L.α j ^ 2)
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
end LayerScaling
/-- Rescale every layer in a `PrefixBNStack` uniformly by `τ`. -/
def PrefixBNStack.scaleAll {d mPrev : ℕ} {ms : List ℕ} (τ : ℝ) :
    PrefixBNStack d ms mPrev → PrefixBNStack d ms mPrev
  | .nil => .nil
  | .cons head tail => .cons (head.scaleAll τ) (tail.scaleAll τ)
@[simp] lemma PrefixBNStack.scaleAll_nil {d : ℕ} (τ : ℝ) :
    (PrefixBNStack.nil : PrefixBNStack d [] d).scaleAll τ = .nil := by rfl
@[simp] lemma PrefixBNStack.scaleAll_cons {d m₁ mPrev : ℕ} {ms : List ℕ} (τ : ℝ)
    (head : HiddenBNLayer d m₁) (tail : PrefixBNStack m₁ ms mPrev) :
    (PrefixBNStack.cons head tail).scaleAll τ = .cons (head.scaleAll τ) (tail.scaleAll τ) := by rfl
private lemma regSq_scaleAll_prefix {d mPrev : ℕ} {ms : List ℕ} (τ : ℝ)
    (P : PrefixBNStack d ms mPrev) : (P.scaleAll τ).regSq = τ ^ 2 * P.regSq := by
  induction P with
  | nil => simp
  | cons _ _ ih => simp only [PrefixBNStack.scaleAll_cons, PrefixBNStack.regSq_cons,
      regSq_scaleAll_layer, ih]; ring
private lemma eval_scaleAll_cons_smul {n d m₁ mPrev : ℕ} {ms : List ℕ} {τ c : ℝ} (hτ : 0 < τ)
    (hc : 0 < c) (head : HiddenBNLayer d m₁) (tail : PrefixBNStack m₁ ms mPrev)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    ((PrefixBNStack.cons head tail).scaleAll τ).eval (c • X) =
      τ • (PrefixBNStack.cons head tail).eval X := by
  induction tail generalizing d c with
  | nil => simp [head.forward_scaleAll_smul hτ hc]
  | cons h₂ _ ih =>
    rw [PrefixBNStack.scaleAll_cons, PrefixBNStack.eval_cons, PrefixBNStack.eval_cons,
      head.forward_scaleAll_smul hτ hc]; exact ih hτ h₂ (head.forward X)
/-- Dichotomy for `PrefixBNStack.scaleAll`: either `ms = []` or `eval` and `regSq` scale. -/
theorem PrefixBNStack.eval_scaleAll_cases {n d mPrev : ℕ} {ms : List ℕ} {τ : ℝ} (hτ : 0 < τ)
    (P : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ) :
    (ms = [] ∧ d = mPrev ∧ (P.scaleAll τ).eval X = P.eval X ∧ P.regSq = 0) ∨
      ((P.scaleAll τ).eval X = τ • P.eval X ∧ (P.scaleAll τ).regSq = τ ^ 2 * P.regSq) := by
  cases P with
  | nil => exact Or.inl ⟨rfl, rfl, rfl, PrefixBNStack.regSq_nil⟩
  | cons head tail =>
    exact Or.inr ⟨by simpa only [one_smul] using eval_scaleAll_cons_smul hτ zero_lt_one head tail X,
      regSq_scaleAll_prefix τ (.cons head tail)⟩
section FixedArch
variable {n d mIn mOut m₁ mPrev mLast C : ℕ}
private lemma forward_scaleWeights_eval_scaleAll {ms : List ℕ} {τ : ℝ} (hτ : 0 < τ)
    (P : PrefixBNStack d ms mPrev) (L : HiddenBNLayer mPrev mLast) (X : Matrix (Fin n) (Fin d) ℝ) :
    (L.scaleWeights τ).forward ((P.scaleAll τ).eval X) = L.forward (P.eval X) := by
  rcases P.eval_scaleAll_cases hτ X with ⟨_, _, heval, _⟩ | ⟨heval, _⟩
  · rw [heval, L.forward_scaleWeights hτ]
  · rw [heval, (L.scaleWeights τ).forward_smul_input hτ, L.forward_scaleWeights hτ]
private def HiddenBNLayer.scaleBN (η : Fin mOut → ℝ) (L : HiddenBNLayer mIn mOut) :
    HiddenBNLayer mIn mOut := ⟨L.W, fun j ↦ η j * L.γ j, fun j ↦ η j * L.α j⟩
private def HiddenBNLayer.bnNorm (L : HiddenBNLayer mIn mOut) (j : Fin mOut) : ℝ :=
  Real.sqrt (L.γ j ^ 2 + L.α j ^ 2)
private def HiddenBNLayer.unitNormalize (L : HiddenBNLayer mIn mOut) : HiddenBNLayer mIn mOut :=
  ⟨L.W, fun j ↦ if L.bnNorm j = 0 then 1 else L.γ j / L.bnNorm j,
    fun j ↦ if L.bnNorm j = 0 then 0 else L.α j / L.bnNorm j⟩
private lemma regSq_add_sum (L : HiddenBNLayer mIn mOut) (c : Fin mOut → ℝ) :
    L.regSq + ∑ j, c j = ‖L.W‖ ^ 2 + ∑ j, (L.γ j ^ 2 + L.α j ^ 2 + c j) := by
  rw [HiddenBNLayer.regSq_def]; simp only [Finset.sum_add_distrib]; ring
private lemma colVec_forward_scaleBN {η : Fin mOut → ℝ} (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) {j : Fin mOut} (hη : 0 ≤ η j) :
    colVec ((L.scaleBN η).forward A) j = η j • colVec (L.forward A) j := by
  simp only [HiddenBNLayer.scaleBN, colVec_hiddenBNLayer_forward, batchNormVec_smul_params,
    reluVec_smul_of_nonneg hη]
private lemma isUnitBN_unitNormalize (L : HiddenBNLayer mIn mOut) : L.unitNormalize.IsUnitBN := by
  rw [HiddenBNLayer.isUnitBN_iff]; intro j; dsimp only [HiddenBNLayer.unitNormalize]
  split_ifs with hs; · norm_num
  · dsimp only [HiddenBNLayer.bnNorm] at hs ⊢
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact div_self fun h ↦ hs (by simp [h])
private lemma colVec_forward_eq_bnNorm_smul (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) (j : Fin mOut) :
    colVec (L.forward A) j = L.bnNorm j • colVec (L.unitNormalize.forward A) j := by
  simp only [colVec_hiddenBNLayer_forward, HiddenBNLayer.unitNormalize]; split_ifs with hs
  · have h := Real.sq_sqrt (add_nonneg (sq_nonneg (L.γ j)) (sq_nonneg (L.α j)))
    change L.bnNorm j ^ 2 = _ at h; rw [hs, zero_pow two_ne_zero] at h
    simp [hs, show L.γ j = 0 by nlinarith [sq_nonneg (L.γ j), sq_nonneg (L.α j)],
      show L.α j = 0 by nlinarith [sq_nonneg (L.γ j), sq_nonneg (L.α j)]]
  · rw [← reluVec_smul_of_nonneg (show 0 ≤ L.bnNorm j from Real.sqrt_nonneg _),
      ← batchNormVec_smul_params, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
private lemma sum_scaleBN_effReg {L : HiddenBNLayer mIn mOut} (hU : L.IsUnitBN) {r : Fin mOut → ℝ}
    (hr : ∀ j, 0 ≤ r j) : (∑ j, ((L.scaleBN fun k ↦ Real.sqrt (r k)).γ j ^ 2 +
      (L.scaleBN fun k ↦ Real.sqrt (r k)).α j ^ 2 + (r j / Real.sqrt (r j)) ^ 2)) =
      ∑ j, 2 * r j := Finset.sum_congr rfl fun j _ ↦ by
  dsimp only [HiddenBNLayer.scaleBN]; have hj := (HiddenBNLayer.isUnitBN_iff _).mp hU j
  rcases (hr j).eq_or_lt with hj0 | hpos; · simp [← hj0]
  · have hsq : Real.sqrt (r j) ^ 2 = r j := Real.sq_sqrt (hr j)
    have h1 : (Real.sqrt (r j) * L.γ j) ^ 2 + (Real.sqrt (r j) * L.α j) ^ 2 = r j := by nlinarith
    rw [h1, div_pow, hsq]; field_simp [hpos.ne']; ring
private lemma sum_bnNorm_mul_le (L : HiddenBNLayer mIn mOut) (r : Fin mOut → ℝ) :
    ∑ j, L.bnNorm j * r j ≤ (1 / 2 : ℝ) * ∑ j, (L.γ j ^ 2 + L.α j ^ 2 + r j ^ 2) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [HiddenBNLayer.bnNorm]
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (L.γ j)) (sq_nonneg (L.α j))),
    sq_nonneg (Real.sqrt (L.γ j ^ 2 + L.α j ^ 2) - r j)]
private lemma ciInf_add_scaled_penalty {α : Type*} {f R : α → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ x, 0 ≤ f x) (hR : ∀ x, 0 ≤ R x) (scale : ℝ → α → α)
    (hscale : ∀ {τ : ℝ}, 0 < τ → ∀ x, f (scale τ x) = f x ∧ R (scale τ x) = τ ^ 2 * R x) :
    (⨅ x : α, (f x + (β / 2) * R x)) = ⨅ x : α, f x := by
  by_cases hne : Nonempty α
  · have hbE : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    have hbP : BddBelow (Set.range fun x ↦ f x + (β / 2) * R x) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (hf x) (mul_nonneg (by linarith) (hR x))⟩
    refine le_antisymm (le_ciInf fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (ciInf_mono hbE fun x ↦ by linarith [mul_nonneg (by linarith : 0 ≤ β / 2) (hR x)])
    have hd : 0 < β * R x + 1 := by nlinarith [hR x]
    set τ := Real.sqrt (ε / (β * R x + 1))
    obtain ⟨hfτ, hRτ⟩ := hscale (Real.sqrt_pos.mpr (div_pos hε hd)) x
    have hb : (β / 2) * R (scale τ x) ≤ ε := by
      rw [hRτ, Real.sq_sqrt (div_nonneg hε.le hd.le),
        show β / 2 * (ε / (β * R x + 1) * R x) = (ε * (β * R x / 2)) / (β * R x + 1) by ring,
        div_le_iff₀ hd]; nlinarith [hR x]
    exact (ciInf_le hbP (scale τ x)).trans (by linarith)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, iInf, show Set.range (fun x : α ↦ f x + (β / 2) * R x) = ∅ by ext; simp,
      show Set.range f = ∅ by ext; simp]
private lemma ciInf_eq_sInf_of_rescaling {α : Type*} {E S : α → ℝ} {P : α → Prop}
    (hE : ∀ x, 0 ≤ E x) (hS : ∀ x, 0 ≤ S x) (hP : Nonempty α → ∃ x, P x)
    (toE toS : α → α) (htoE : ∀ x, P x → E (toE x) = S x)
    (htoS : ∀ x, P (toS x) ∧ S (toS x) ≤ E x) :
    (⨅ x : α, E x) = sInf {val : ℝ | ∃ x : α, P x ∧ val = S x} := by
  by_cases hne : Nonempty α
  · obtain ⟨x₀, hx₀⟩ := hP hne
    have hbE : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hE x⟩
    have hbS : BddBelow {val : ℝ | ∃ x : α, P x ∧ val = S x} :=
      ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hS x⟩
    refine le_antisymm (le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_) (le_ciInf fun x ↦
      (csInf_le hbS ⟨toS x, (htoS x).1, rfl⟩).trans (htoS x).2)
    rintro _ ⟨x, hx, rfl⟩; rw [← htoE x hx]; exact ciInf_le hbE (toE x)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, show Set.range E = ∅ by ext; simp,
      show {val : ℝ | ∃ x : α, P x ∧ val = S x} = ∅ by ext; simp]
/-- Rescale all prefix layers and `W^{(L-1)}` of a deep scalar BN network by `τ`. -/
def DeepScalarParams.scalePrefixWeights {ms : List ℕ} (τ : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) : DeepScalarParams d ms mPrev mLast :=
  ⟨θ.prefixLayers.scaleAll τ, θ.lastHidden.scaleWeights τ, θ.wOut⟩
/-- Positive prefix-and-weight scaling preserves `forward` and scales prefix/weight `regSq`. -/
theorem DeepScalarParams.forward_and_regSq_scalePrefixWeights {ms : List ℕ} {τ : ℝ} (hτ : 0 < τ)
    (θ : DeepScalarParams d ms mPrev mLast) (X : Matrix (Fin n) (Fin d) ℝ) :
    (θ.scalePrefixWeights τ).forward X = θ.forward X ∧
      (θ.scalePrefixWeights τ).prefixLayers.regSq + ‖(θ.scalePrefixWeights τ).lastHidden.W‖ ^ 2 =
        τ ^ 2 * (θ.prefixLayers.regSq + ‖θ.lastHidden.W‖ ^ 2) := by
  refine ⟨by rw [forward_def, forward_def]; simp [scalePrefixWeights,
    forward_scaleWeights_eval_scaleAll hτ], ?_⟩
  simp only [scalePrefixWeights, HiddenBNLayer.scaleWeights, regSq_scaleAll_prefix,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Effective-regularization reduction for deep scalar BN networks (`0 ≤ β`). -/
theorem deepScalarPrimalVal_eq_effReg (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β =
      ⨅ θ : DeepScalarParams d ms mPrev mLast, deepScalarEffRegObj X y β θ := by
  have hd : ∀ θ : DeepScalarParams d ms mPrev mLast, deepScalarPrimalObj X y β θ =
      deepScalarEffRegObj X y β θ + (β / 2) * (θ.prefixLayers.regSq + ‖θ.lastHidden.W‖ ^ 2) :=
    fun θ ↦ by rw [deepScalarPrimalObj_def, deepScalarEffRegObj_def, add_assoc, regSq_add_sum]; ring
  rw [deepScalarPrimalVal_def]; simp_rw [hd]
  refine ciInf_add_scaled_penalty hβ (fun _ ↦ by rw [deepScalarEffRegObj_def]; positivity)
    (fun θ ↦ add_nonneg θ.prefixLayers.regSq_nonneg (sq_nonneg _))
    DeepScalarParams.scalePrefixWeights fun {τ} hτ θ ↦ ?_
  obtain ⟨hfwd, hreg⟩ := θ.forward_and_regSq_scalePrefixWeights hτ X
  exact ⟨by rw [deepScalarEffRegObj_def, deepScalarEffRegObj_def, hfwd]; rfl, hreg⟩
/-- Equivalence between unscaled weight-decay and unit-circle `ℓ₁` deep scalar BN problems. -/
theorem deepScalar_scaling_equivalence (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β =
      deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β := by
  let toE (θ : DeepScalarParams d ms mPrev mLast) : DeepScalarParams d ms mPrev mLast :=
    ⟨θ.prefixLayers, θ.lastHidden.scaleBN (fun j ↦ Real.sqrt |θ.wOut j|),
      fun j ↦ θ.wOut j / Real.sqrt |θ.wOut j|⟩
  let toS (θ : DeepScalarParams d ms mPrev mLast) : DeepScalarParams d ms mPrev mLast :=
    ⟨θ.prefixLayers, θ.lastHidden.unitNormalize, fun j ↦ θ.lastHidden.bnNorm j * θ.wOut j⟩
  rw [deepScalarPrimalVal_eq_effReg ms X y hβ, deepScalarScaledVal_def]
  refine ciInf_eq_sInf_of_rescaling (fun _ ↦ by rw [deepScalarEffRegObj_def]; positivity)
    (fun _ ↦ by rw [deepScalarScaledObj_def]; positivity)
    (fun ⟨θ₀⟩ ↦ ⟨⟨θ₀.prefixLayers, ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩, 0⟩, by
      rw [HiddenBNLayer.isUnitBN_iff]; intro _; norm_num⟩)
    toE toS (fun θ hUnit ↦ ?_) (fun θ ↦ ⟨isUnitBN_unitNormalize θ.lastHidden, ?_⟩)
  · have hfwd : (toE θ).forward X = θ.forward X := by
      rw [DeepScalarParams.forward_def, DeepScalarParams.forward_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [toE]
      rw [colVec_forward_scaleBN θ.lastHidden _ (Real.sqrt_nonneg _), smul_smul]
      by_cases hw : θ.wOut j = 0; · simp [hw]
      · rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (abs_pos.mpr hw)).ne']
    rw [deepScalarEffRegObj_def, deepScalarScaledObj_def, hfwd]; congr 1
    simp_rw [toE, show ∀ j, (θ.wOut j / Real.sqrt |θ.wOut j|) ^ 2 =
      (|θ.wOut j| / Real.sqrt |θ.wOut j|) ^ 2 from fun _ ↦ by rw [div_pow, div_pow, sq_abs]]
    rw [sum_scaleBN_effReg hUnit fun _ ↦ abs_nonneg _, ← Finset.mul_sum]; ring
  · have hfwd : (toS θ).forward X = θ.forward X := by
      rw [DeepScalarParams.forward_def, DeepScalarParams.forward_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [toS]
      rw [colVec_forward_eq_bnNorm_smul θ.lastHidden _ j, smul_smul, mul_comm]
    rw [deepScalarScaledObj_def, deepScalarEffRegObj_def, hfwd]
    have hle := sum_bnNorm_mul_le θ.lastHidden fun j ↦ |θ.wOut j|
    simp only [sq_abs] at hle
    have habs : (∑ j, |(toS θ).wOut j|) = ∑ j, θ.lastHidden.bnNorm j * |θ.wOut j| :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [toS, HiddenBNLayer.bnNorm]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
/-- Two-layer scalar specialization (`ms = []`) of the BN rescaling equivalence for `0 ≤ β`. -/
theorem twoLayerScalar_scaling_equivalence (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β =
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β :=
  deepScalar_scaling_equivalence [] X y hβ

/-! ### 2. Vector-Output Rescaling Equivalence -/
/-- Effective-regularization intermediate objective for vector-output deep BN networks. -/
def deepVectorEffRegObj {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (β : ℝ) (θ : DeepVectorParams d ms mPrev mLast C) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
    (β / 2) * ∑ j : Fin mLast, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + ‖θ.wOut j‖ ^ 2)
lemma deepVectorEffRegObj_def {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (θ : DeepVectorParams d ms mPrev mLast C) :
    deepVectorEffRegObj X Y β θ = (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
      (β / 2) * ∑ j : Fin mLast,
        (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + ‖θ.wOut j‖ ^ 2) := by rfl
/-- Effective-regularization reduction for vector-output deep BN networks (`0 ≤ β`). -/
theorem deepVectorPrimalVal_eq_effReg (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    deepVectorPrimalVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β =
      ⨅ θ : DeepVectorParams d ms mPrev mLast C, deepVectorEffRegObj X Y β θ := by
  have hd : ∀ θ : DeepVectorParams d ms mPrev mLast C, deepVectorPrimalObj X Y β θ =
      deepVectorEffRegObj X Y β θ + (β / 2) * (θ.prefixLayers.regSq + ‖θ.lastHidden.W‖ ^ 2) :=
    fun θ ↦ by rw [deepVectorPrimalObj_def, deepVectorEffRegObj_def, add_assoc, regSq_add_sum]; ring
  rw [deepVectorPrimalVal_def]; simp_rw [hd]
  refine ciInf_add_scaled_penalty hβ (fun _ ↦ by rw [deepVectorEffRegObj_def]; positivity)
    (fun θ ↦ add_nonneg θ.prefixLayers.regSq_nonneg (sq_nonneg _))
    (fun τ θ ↦ ⟨θ.prefixLayers.scaleAll τ, θ.lastHidden.scaleWeights τ, θ.wOut⟩)
    fun {τ} hτ θ ↦ ⟨?_, by simp only [HiddenBNLayer.scaleWeights, regSq_scaleAll_prefix,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring⟩
  have hfwd : (DeepVectorParams.mk (θ.prefixLayers.scaleAll τ) (θ.lastHidden.scaleWeights τ)
      θ.wOut).forward X = θ.forward X := by
    rw [DeepVectorParams.forward_def, DeepVectorParams.forward_def]
    simp only [forward_scaleWeights_eval_scaleAll hτ]
  rw [deepVectorEffRegObj_def, deepVectorEffRegObj_def, hfwd]; rfl
/-- Map a unit-BN deep vector parameter tuple to an equal-objective `deepVectorEffRegObj` tuple. -/
def DeepVectorParams.toEffReg {ms : List ℕ} (θ : DeepVectorParams d ms mPrev mLast C) :
    DeepVectorParams d ms mPrev mLast C :=
  ⟨θ.prefixLayers, θ.lastHidden.scaleBN (fun j ↦ Real.sqrt ‖θ.wOut j‖),
    fun j ↦ (Real.sqrt ‖θ.wOut j‖)⁻¹ • θ.wOut j⟩
/-- Map any deep vector parameter tuple to a unit-BN parameter tuple by normalizing `(γ_j, α_j)`. -/
def DeepVectorParams.toUnitScaled {ms : List ℕ} (θ : DeepVectorParams d ms mPrev mLast C) :
    DeepVectorParams d ms mPrev mLast C :=
  ⟨θ.prefixLayers, θ.lastHidden.unitNormalize, fun j ↦ θ.lastHidden.bnNorm j • θ.wOut j⟩
private lemma vecMulVec_of_colVec_eq (A B : Matrix (Fin n) (Fin mLast) ℝ) (j : Fin mLast)
    (a : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin C)) (hA : colVec A j = a • colVec B j)
    (hw : a • w₁ = w₂) :
    Matrix.vecMulVec (fun i ↦ A i j) (fun c ↦ w₁.ofLp c) =
      Matrix.vecMulVec (fun i ↦ B i j) (fun c ↦ w₂.ofLp c) := by
  ext i c; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hA
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin C) ↦ v.ofLp c) hw
  simp only [colVec_ofLp_apply, PiLp.smul_apply, smul_eq_mul] at hi hc
  simp [Matrix.vecMulVec_apply, hi, ← hc, mul_assoc, mul_left_comm]
/-- Forward preservation and exact objective equality of `toEffReg` on `IsUnitBN`. -/
theorem deepVectorEffRegObj_toEffReg {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (θ : DeepVectorParams d ms mPrev mLast C) :
    θ.toEffReg.forward X = θ.forward X ∧
      (θ.lastHidden.IsUnitBN →
        deepVectorEffRegObj X Y β θ.toEffReg = deepVectorScaledObj X Y β θ) := by
  have hfwd : θ.toEffReg.forward X = θ.forward X := by
    rw [DeepVectorParams.forward_def, DeepVectorParams.forward_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [DeepVectorParams.toEffReg]
    by_cases hw : θ.wOut j = 0; · ext; simp [hw, Matrix.vecMulVec_apply]
    · exact vecMulVec_of_colVec_eq _ _ j _ _ _
        (colVec_forward_scaleBN θ.lastHidden _ (Real.sqrt_nonneg _))
        (smul_inv_smul₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)).ne' _)
  refine ⟨hfwd, fun hUnit ↦ ?_⟩
  rw [deepVectorEffRegObj_def, deepVectorScaledObj_def, hfwd]; congr 1
  simp_rw [DeepVectorParams.toEffReg, show ∀ j, ‖(Real.sqrt ‖θ.wOut j‖)⁻¹ • θ.wOut j‖ ^ 2 =
    (‖θ.wOut j‖ / Real.sqrt ‖θ.wOut j‖) ^ 2 from fun _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]]
  rw [sum_scaleBN_effReg hUnit fun _ ↦ norm_nonneg _, ← Finset.mul_sum]; ring
/-- Unit-BN certification, forward invariance, and objective bound of `toUnitScaled`. -/
theorem deepVectorScaledObj_toUnitScaled {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (θ : DeepVectorParams d ms mPrev mLast C) :
    θ.toUnitScaled.lastHidden.IsUnitBN ∧ θ.toUnitScaled.forward X = θ.forward X ∧
      (0 ≤ β → deepVectorScaledObj X Y β θ.toUnitScaled ≤ deepVectorEffRegObj X Y β θ) := by
  have hfwd : θ.toUnitScaled.forward X = θ.forward X := by
    rw [DeepVectorParams.forward_def, DeepVectorParams.forward_def]
    exact Finset.sum_congr rfl fun j _ ↦ (vecMulVec_of_colVec_eq _ _ j _ _ _
      (colVec_forward_eq_bnNorm_smul θ.lastHidden (θ.prefixLayers.eval X) j) rfl).symm
  refine ⟨isUnitBN_unitNormalize θ.lastHidden, hfwd, fun hβ ↦ ?_⟩
  rw [deepVectorScaledObj_def, deepVectorEffRegObj_def, hfwd]
  have hle := sum_bnNorm_mul_le θ.lastHidden fun j ↦ ‖θ.wOut j‖
  have hn : (∑ j, ‖θ.toUnitScaled.wOut j‖) = ∑ j, θ.lastHidden.bnNorm j * ‖θ.wOut j‖ :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [DeepVectorParams.toUnitScaled, HiddenBNLayer.bnNorm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith
/-- Equivalence between unscaled weight-decay and unit-circle mixed-`ℓ_{1,2}` deep vector BN. -/
theorem deepVector_scaling_equivalence (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    deepVectorPrimalVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β =
      deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β := by
  rw [deepVectorPrimalVal_eq_effReg ms X Y hβ, deepVectorScaledVal_def]
  exact ciInf_eq_sInf_of_rescaling (fun _ ↦ by rw [deepVectorEffRegObj_def]; positivity)
    (fun _ ↦ by rw [deepVectorScaledObj_def]; positivity)
    (fun ⟨θ₀⟩ ↦ ⟨⟨θ₀.prefixLayers, ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩, 0⟩, by
      rw [HiddenBNLayer.isUnitBN_iff]; intro _; norm_num⟩)
    DeepVectorParams.toEffReg DeepVectorParams.toUnitScaled
    (fun θ hUnit ↦ (deepVectorEffRegObj_toEffReg X Y β θ).2 hUnit)
    (fun θ ↦ ⟨(deepVectorScaledObj_toUnitScaled X Y β θ).1,
      (deepVectorScaledObj_toUnitScaled X Y β θ).2.2 hβ⟩)
/-- Two-layer vector-output specialization (`ms = []`) of the BN rescaling equivalence (`0 ≤ β`). -/
theorem twoLayerVector_scaling_equivalence (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β :=
  deepVector_scaling_equivalence [] X Y hβ

/-! ### 3. Scalar and Vector Weak Duality -/
private lemma quadratic_dual_le_primal {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y v yhat : H) :
    -(1 / 2 : ℝ) * ‖v - y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 + ⟪v, yhat⟫_ℝ := by
  have h1 := norm_sub_sq_real v y; have h2 := norm_sub_sq_real yhat y
  have h3 : 0 ≤ ‖(yhat + v) - y‖ ^ 2 := sq_nonneg _
  have h4 : ‖(yhat + v) - y‖ ^ 2 =
      ‖yhat‖ ^ 2 + 2 * ⟪v, yhat⟫_ℝ + ‖v‖ ^ 2 - 2 * ⟪yhat, y⟫_ℝ - 2 * ⟪v, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm v yhat]; ring
  linarith
private lemma csSup_le_csInf_of_pointwise {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {D : α → ℝ} {S : β → ℝ} {a₀ : α} {b₀ : β} (ha₀ : P a₀) (hb₀ : Q b₀)
    (hle : ∀ {a b}, P a → Q b → D a ≤ S b) :
    sSup {v | ∃ a, P a ∧ v = D a} ≤ sInf {v | ∃ b, Q b ∧ v = S b} := by
  refine csSup_le ⟨D a₀, a₀, ha₀, rfl⟩ ?_; rintro _ ⟨_, ha, rfl⟩
  refine le_csInf ⟨S b₀, b₀, hb₀, rfl⟩ ?_; rintro _ ⟨_, hb, rfl⟩; exact hle ha hb
/-- The zero vector is dual-feasible for `IsDeepScalarDualFeasible` whenever `0 ≤ β`. -/
theorem isDeepScalarDualFeasible_zero (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : IsDeepScalarDualFeasible (mPrev := mPrev) ms X β 0 := by
  rw [isDeepScalarDualFeasible_def]; intro _ _ _ _ _; simpa using hβ
/-- Upper bound `scalarDualObj y v ≤ (1/2) ‖y‖²` for every dual vector `v`. -/
theorem scalarDualObj_le_half_norm_sq (y v : EuclideanSpace ℝ (Fin n)) :
    scalarDualObj y v ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [scalarDualObj_def]; linarith [sq_nonneg ‖v - y‖]
private lemma abs_inner_forward_le_of_dualFeasible {ms : List ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {β : ℝ} {v : EuclideanSpace ℝ (Fin n)} {θ : DeepScalarParams d ms mPrev mLast}
    (hUnit : θ.lastHidden.IsUnitBN) (hv : IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v) :
    |⟪v, θ.forward X⟫_ℝ| ≤ β * ∑ j : Fin mLast, |θ.wOut j| := by
  rw [DeepScalarParams.forward_def, inner_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_smul_right, abs_mul, colVec_hiddenBNLayer_forward, mul_comm β]
  exact mul_le_mul_of_nonneg_left
    ((isDeepScalarDualFeasible_def ms X β v).mp hv θ.prefixLayers (colVec θ.lastHidden.W j)
      (θ.lastHidden.γ j) (θ.lastHidden.α j) ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j))
    (abs_nonneg _)
/-- Pointwise weak duality for scalar-output deep BN networks. -/
theorem scalarDualObj_le_deepScalarScaledObj {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {θ : DeepScalarParams d ms mPrev mLast} (hUnit : θ.lastHidden.IsUnitBN)
    (hv : IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v) :
    scalarDualObj y v ≤ deepScalarScaledObj X y β θ := by
  rw [scalarDualObj_def, deepScalarScaledObj_def]
  have hpair := (le_abs_self _).trans (abs_inner_forward_le_of_dualFeasible hUnit hv)
  exact (quadratic_dual_le_primal y v (θ.forward X)).trans (by linarith)
/-- Optimal-value weak duality `d_L^* ≤ p_L^*` (scaled) for scalar-output deep BN networks. -/
theorem deepScalarDualVal_le_scaledVal (ms : List ℕ) [Nonempty (PrefixBNStack d ms mPrev)]
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarDualVal (mPrev := mPrev) ms X y β ≤
      deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β := by
  obtain ⟨P₀⟩ := ‹Nonempty (PrefixBNStack d ms mPrev)›
  rw [deepScalarDualVal_def, deepScalarScaledVal_def]
  exact csSup_le_csInf_of_pointwise (a₀ := 0) (b₀ := ⟨P₀, ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩, 0⟩)
    (isDeepScalarDualFeasible_zero ms X hβ)
    (by rw [HiddenBNLayer.isUnitBN_iff]; intro _; norm_num)
    fun hv hU ↦ scalarDualObj_le_deepScalarScaledObj X y hU hv
/-- Optimal-value weak duality `d_L^* ≤ p_L^*` (unscaled) for scalar-output deep BN networks. -/
theorem deepScalarDualVal_le_primalVal (ms : List ℕ) [Nonempty (PrefixBNStack d ms mPrev)]
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarDualVal (mPrev := mPrev) ms X y β ≤
      deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β := by
  rw [deepScalar_scaling_equivalence ms X y hβ]; exact deepScalarDualVal_le_scaledVal ms X y hβ
/-- Two-layer scalar weak duality `d_2^* ≤ p_2^*` (scaled) for `0 ≤ β`. -/
theorem twoLayerScalarDualVal_le_scaledVal (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarDualVal (mPrev := d) [] X y β ≤
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β :=
  deepScalarDualVal_le_scaledVal [] X y hβ
/-- Two-layer scalar weak duality `d_2^* ≤ p_2^*` (unscaled) for `0 ≤ β`. -/
theorem twoLayerScalarDualVal_le_primalVal (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    deepScalarDualVal (mPrev := d) [] X y β ≤
      deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β :=
  deepScalarDualVal_le_primalVal [] X y hβ
/-- The zero matrix is dual-feasible for `IsDeepVectorDualFeasible` whenever `0 ≤ β`. -/
theorem isDeepVectorDualFeasible_zero (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : IsDeepVectorDualFeasible (mPrev := mPrev) (C := C) ms X β 0 := by
  rw [isDeepVectorDualFeasible_def]; intro _ _ _ _ _; simpa using hβ
/-- Upper bound `vectorDualObj Y V ≤ (1/2) ‖Y‖_F²` for every dual matrix `V`. -/
theorem vectorDualObj_le_half_norm_sq (Y V : Matrix (Fin n) (Fin C) ℝ) :
    vectorDualObj Y V ≤ (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by
  rw [vectorDualObj_def]; linarith [sq_nonneg ‖V - Y‖]
/-- Pointwise weak duality for vector-output deep BN networks. -/
theorem vectorDualObj_le_deepVectorScaledObj {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} {V : Matrix (Fin n) (Fin C) ℝ}
    {θ : DeepVectorParams d ms mPrev mLast C} (hUnit : θ.lastHidden.IsUnitBN)
    (hV : IsDeepVectorDualFeasible (mPrev := mPrev) (C := C) ms X β V) :
    vectorDualObj Y V ≤ deepVectorScaledObj X Y β θ := by
  have hinner : ∀ (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin C)),
      ⟪V, Matrix.vecMulVec u.ofLp w.ofLp⟫_ℝ = ⟪Vᵀ.toEuclideanLin u, w⟫_ℝ := fun u w ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmul : (Vᵀ.toEuclideanLin u).ofLp c = ∑ i, V i c * u.ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    simp only [RCLike.inner_apply, conj_trivial, hmul, Finset.mul_sum, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [vectorDualObj_def, deepVectorScaledObj_def]
  have hpair : ⟪V, θ.forward X⟫_ℝ ≤ β * ∑ j : Fin mLast, ‖θ.wOut j‖ := by
    rw [DeepVectorParams.forward_def, inner_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (fun i ↦ (θ.lastHidden.forward (θ.prefixLayers.eval X)) i j) =
      (colVec (θ.lastHidden.forward (θ.prefixLayers.eval X)) j).ofLp from
      funext fun i ↦ (colVec_ofLp_apply _ _ i).symm, hinner, colVec_hiddenBNLayer_forward]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((isDeepVectorDualFeasible_def ms X β V).mp hV θ.prefixLayers (colVec θ.lastHidden.W j)
        (θ.lastHidden.γ j) (θ.lastHidden.α j) ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j))
      (norm_nonneg _))
  exact (quadratic_dual_le_primal Y V (θ.forward X)).trans (by linarith)
/-- Optimal-value weak duality `d_{Lv}^* ≤ p_{Lv}^*` (scaled) for vector-output deep BN networks. -/
theorem deepVectorDualVal_le_scaledVal (ms : List ℕ) [Nonempty (PrefixBNStack d ms mPrev)]
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    deepVectorDualVal (mPrev := mPrev) (C := C) ms X Y β ≤
      deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β := by
  obtain ⟨P₀⟩ := ‹Nonempty (PrefixBNStack d ms mPrev)›
  rw [deepVectorDualVal_def, deepVectorScaledVal_def]
  exact csSup_le_csInf_of_pointwise (a₀ := 0) (b₀ := ⟨P₀, ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩, 0⟩)
    (isDeepVectorDualFeasible_zero ms X hβ)
    (by rw [HiddenBNLayer.isUnitBN_iff]; intro _; norm_num)
    fun hV hU ↦ vectorDualObj_le_deepVectorScaledObj X Y hU hV
/-- Optimal-value weak duality `d_{Lv}^* ≤ p_{Lv}^*` (unscaled) for vector-output deep BN. -/
theorem deepVectorDualVal_le_primalVal (ms : List ℕ) [Nonempty (PrefixBNStack d ms mPrev)]
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    deepVectorDualVal (mPrev := mPrev) (C := C) ms X Y β ≤
      deepVectorPrimalVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β := by
  rw [deepVector_scaling_equivalence ms X Y hβ]; exact deepVectorDualVal_le_scaledVal ms X Y hβ

/-! ### 4. Arbitrary Convex Loss Extension via Legendre–Fenchel Duality -/
/-- Scaled primal objective `L(f_{θ,L}(X)) + β ‖w^{(L)}‖₁` in `EReal` for an arbitrary loss. -/
def deepGeneralLossScaledObj {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) : EReal :=
  lossFn (θ.forward X) + ((β * ∑ j : Fin mLast, |θ.wOut j| : ℝ) : EReal)
lemma deepGeneralLossScaledObj_def {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) (θ : DeepScalarParams d ms mPrev mLast) :
    deepGeneralLossScaledObj X lossFn β θ =
      lossFn (θ.forward X) + ((β * ∑ j : Fin mLast, |θ.wOut j| : ℝ) : EReal) := by rfl
/-- Optimal scaled primal value in `EReal` for an arbitrary loss functional `lossFn`. -/
def deepGeneralLossScaledVal (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) : EReal :=
  sInf {val | ∃ θ : DeepScalarParams d ms mPrev mLast,
    θ.lastHidden.IsUnitBN ∧ val = deepGeneralLossScaledObj X lossFn β θ}
lemma deepGeneralLossScaledVal_def (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) :
    deepGeneralLossScaledVal (mPrev := mPrev) (mLast := mLast) ms X lossFn β =
      sInf {val | ∃ θ : DeepScalarParams d ms mPrev mLast,
        θ.lastHidden.IsUnitBN ∧ val = deepGeneralLossScaledObj X lossFn β θ} := by rfl
/-- Fenchel dual objective `-L^*(-v)` in `EReal` associated to `lossFn`. -/
def generalLossDualObj (lossFn : EuclideanSpace ℝ (Fin n) → EReal)
    (v : EuclideanSpace ℝ (Fin n)) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) lossFn (-v)
lemma generalLossDualObj_def (lossFn : EuclideanSpace ℝ (Fin n) → EReal)
    (v : EuclideanSpace ℝ (Fin n)) :
    generalLossDualObj lossFn v =
      -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) lossFn (-v) := by rfl
/-- Optimal Fenchel dual value in `EReal` over `IsDeepScalarDualFeasible ms X β`. -/
def generalLossDualVal (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) : EReal :=
  sSup {val | ∃ v : EuclideanSpace ℝ (Fin n),
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ∧ val = generalLossDualObj lossFn v}
lemma generalLossDualVal_def (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) :
    generalLossDualVal (mPrev := mPrev) ms X lossFn β =
      sSup {val | ∃ v : EuclideanSpace ℝ (Fin n),
        IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ∧
          val = generalLossDualObj lossFn v} := by rfl
/-- Pointwise Fenchel weak duality for arbitrary extended-real losses. -/
theorem generalLossDualObj_le_scaledObj {ms : List ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) {β : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {θ : DeepScalarParams d ms mPrev mLast} (hUnit : θ.lastHidden.IsUnitBN)
    (hv : IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v) :
    generalLossDualObj lossFn v ≤ deepGeneralLossScaledObj X lossFn β θ := by
  rw [generalLossDualObj_def, deepGeneralLossScaledObj_def]
  set z := θ.forward X; set c : ℝ := β * ∑ j : Fin mLast, |θ.wOut j|
  have hpair : ⟪v, z⟫_ℝ ≤ c :=
    (le_abs_self _).trans (abs_inner_forward_le_of_dualFeasible hUnit hv)
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) lossFn z (-v)
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm v z] at hfy
  rcases eq_bot_or_bot_lt (lossFn z) with hbot | hbot
  · rw [TauCeti.fenchelConjugate_eq_top_of_eq_bot (innerₗ (EuclideanSpace ℝ (Fin n))) hbot (-v),
      EReal.neg_top]; exact bot_le
  · rcases eq_top_or_lt_top (lossFn z) with htop | htop
    · rw [htop, EReal.top_add_coe]; exact le_top
    · lift lossFn z to ℝ using ⟨htop.ne, hbot.ne'⟩ with r hr
      rw [← EReal.coe_sub] at hfy
      have hle := (EReal.coe_le_coe_iff.mpr (by linarith : -(r + c) ≤ -⟪v, z⟫_ℝ - r)).trans hfy
      simpa [← EReal.coe_neg, ← EReal.coe_add] using EReal.neg_le_neg_iff.mpr hle
/-- Optimal-value Fenchel weak duality `generalLossDualVal ≤ deepGeneralLossScaledVal`. -/
theorem generalLossDualVal_le_scaledVal (ms : List ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (lossFn : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) :
    generalLossDualVal (mPrev := mPrev) ms X lossFn β ≤
      deepGeneralLossScaledVal (mPrev := mPrev) (mLast := mLast) ms X lossFn β := by
  rw [generalLossDualVal_def, deepGeneralLossScaledVal_def]
  refine sSup_le ?_; rintro _ ⟨_, hv, rfl⟩; refine le_sInf ?_; rintro _ ⟨_, hU, rfl⟩
  exact generalLossDualObj_le_scaledObj X lossFn hU hv

private lemma fenchelConjugate_half_norm_sq_sub {n : ℕ} (y v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) v =
      (((1 / 2 : ℝ) * ‖v‖ ^ 2 + ⟪y, v⟫_ℝ : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hns : 0 ≤ (1 / 2 : ℝ) * ‖(z - y) - v‖ ^ 2 := by positivity
    have hsq : ‖(z - y) - v‖ ^ 2 = ‖z - y‖ ^ 2 - 2 * ⟪z - y, v⟫_ℝ + ‖v‖ ^ 2 :=
      norm_sub_sq_real (z - y) v
    have hin : ⟪z, v⟫_ℝ = ⟪z - y, v⟫_ℝ + ⟪y, v⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith
  · refine le_iSup_of_le (y + v) ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, add_sub_cancel_left,
      inner_add_left, real_inner_self_eq_norm_sq]
    linarith

/-- Counterexample refuting the literal dual display in `sec:arbitrary_loss`
(`iclr2022_conference.tex:1060`):
1. For `lossFn z = (1/2) ‖z - y‖²` at `n = 1, y = [1], v = [1]`, the literal objective `-L^*(v)`
   evaluates to `-3 / 2` instead of `-L^*(-v) = 1 / 2`.
2. Omitting `ReLU` in `|vᵀ BN(A^{(L-2)} w)| ≤ β` violates weak duality: at `n = 3, d = 1`,
   `X = [1; -1; 0]`, `y = [1, 1, -2]`, `β = 1 / 2`, `v = -y` satisfies the un-ReLU'd constraint
   for all `(w, γ, α)` (`γ² + α² = 1`) and attains literal dual objective `-L^*(v) = 3`, strictly
   above `deepGeneralLossScaledVal [] X lossFn (1 / 2) < 3`. -/
theorem generalLossDual_literal_counterexample :
    (let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1];
     let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1];
     let lossFn₁ : EuclideanSpace ℝ (Fin 1) → EReal :=
       fun z ↦ (((1 / 2 : ℝ) * ‖z - y₁‖ ^ 2 : ℝ) : EReal);
     (-TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lossFn₁ v₁ =
         ((-3 / 2 : ℝ) : EReal)) ∧
       generalLossDualObj lossFn₁ v₁ = ((1 / 2 : ℝ) : EReal)) ∧
    (let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![0]];
     let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -2];
     let v : EuclideanSpace ℝ (Fin 3) := -y;
     let lossFn : EuclideanSpace ℝ (Fin 3) → EReal :=
       fun z ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal);
     (∀ (w : EuclideanSpace ℝ (Fin 1)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
       |⟪v, batchNormVec (X.toEuclideanLin w) γ α⟫_ℝ| ≤ (1 / 2 : ℝ)) ∧
     (-TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) lossFn v = (3 : EReal)) ∧
     (∃ θ : DeepScalarParams 1 [] 1 1, θ.lastHidden.IsUnitBN ∧
       deepGeneralLossScaledObj X lossFn (1 / 2) θ < (3 : EReal)) ∧
     deepGeneralLossScaledVal (mPrev := 1) (mLast := 1) [] X lossFn (1 / 2) < (3 : EReal)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    set v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hnorm : ‖v₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [v₁]
    have hin : ⟪y₁, v₁⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [y₁, v₁]
    have hneg : ⟪y₁, -v₁⟫_ℝ = -1 := by rw [inner_neg_right, hin]
    rw [fenchelConjugate_half_norm_sq_sub, hnorm, hin, ← EReal.coe_neg]
    refine ⟨by norm_num, ?_⟩
    rw [generalLossDualObj_def, fenchelConjugate_half_norm_sq_sub, norm_neg, hnorm, hneg,
      ← EReal.coe_neg]
    norm_num
  · dsimp only
    set X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![0]]
    set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -2]
    set v : EuclideanSpace ℝ (Fin 3) := -y
    set lossFn : EuclideanSpace ℝ (Fin 3) → EReal :=
      fun z ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)
    have hXw : ∀ w : EuclideanSpace ℝ (Fin 1),
        (X.toEuclideanLin w).ofLp 0 = w.ofLp 0 ∧
        (X.toEuclideanLin w).ofLp 1 = -w.ofLp 0 ∧
        (X.toEuclideanLin w).ofLp 2 = 0 := fun w ↦ by
      change (X.mulVec w.ofLp) 0 = _ ∧ (X.mulVec w.ofLp) 1 = _ ∧ (X.mulVec w.ofLp) 2 = _
      simp [X, Matrix.mulVec, dotProduct]
    have hfeas : ∀ (w : EuclideanSpace ℝ (Fin 1)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
        |⟪v, batchNormVec (X.toEuclideanLin w) γ α⟫_ℝ| ≤ (1 / 2 : ℝ) := fun w γ α _ ↦ by
      obtain ⟨hw0, hw1, hw2⟩ := hXw w
      have hc : ∀ i : Fin 3, (centerVec (X.toEuclideanLin w)).ofLp i =
          (X.toEuclideanLin w).ofLp i := fun i ↦ by
        rw [centerVec_ofLp_apply, Fin.sum_univ_three, hw0, hw1, hw2]
        norm_num
      have h1_orth : ⟪y, unitOnesVec 3⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [y, unitOnesVec_ofLp_apply, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hc_orth : ⟪y, centerVec (X.toEuclideanLin w)⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three, hc 0, hc 1, hc 2, hw0, hw1, hw2]
        simp only [y, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [batchNormVec_def, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right,
        hc_orth, h1_orth, mul_zero, mul_zero, add_zero, neg_zero, abs_zero]
      norm_num
    have hy_sq : ‖y‖ ^ 2 = 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [y]; norm_num
    have hdual_val : -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 3))) lossFn v =
        (3 : EReal) := by
      rw [fenchelConjugate_half_norm_sq_sub, show v = -y from rfl, norm_neg, inner_neg_right,
        real_inner_self_eq_norm_sq, hy_sq, ← EReal.coe_neg]
      have h3 : -((1 / 2 : ℝ) * 6 + -6) = (3 : ℝ) := by norm_num
      rw [h3]; rfl
    let θ : DeepScalarParams 1 [] 1 1 :=
      ⟨.nil, ⟨Matrix.of ![![1]], fun _ ↦ 1, fun _ ↦ 0⟩, fun _ ↦ 1 / 4⟩
    have hθ_unit : θ.lastHidden.IsUnitBN := by
      rw [HiddenBNLayer.isUnitBN_iff]; intro _; dsimp only [θ]; norm_num
    have hθ_obj : deepGeneralLossScaledObj X lossFn (1 / 2) θ < (3 : EReal) := by
      have hX1 : (X.toEuclideanLin (colVec θ.lastHidden.W 0)).ofLp 0 = 1 ∧
          (X.toEuclideanLin (colVec θ.lastHidden.W 0)).ofLp 1 = -1 ∧
          (X.toEuclideanLin (colVec θ.lastHidden.W 0)).ofLp 2 = 0 := by
        simpa [θ, colVec_ofLp_apply] using hXw (colVec θ.lastHidden.W 0)
      have hc1 : (centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0))).ofLp 0 = 1 ∧
          (centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0))).ofLp 1 = -1 ∧
          (centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0))).ofLp 2 = 0 := by
        have hs : ∑ i : Fin 3, (X.toEuclideanLin (colVec θ.lastHidden.W 0)).ofLp i = 0 := by
          rw [Fin.sum_univ_three, hX1.1, hX1.2.1, hX1.2.2]; norm_num
        simp only [centerVec_ofLp_apply, hs, hX1.1, hX1.2.1, hX1.2.2]; norm_num
      have hcnorm : ‖centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0))‖ = Real.sqrt 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hc1.1, hc1.2.1, hc1.2.2]
        norm_num
      have hs2_pos : 0 < Real.sqrt 2 := by positivity
      have hfwd : θ.forward X = WithLp.toLp 2 ![(1 / 4 : ℝ) * (Real.sqrt 2)⁻¹, 0, 0] := by
        have hc' : ∀ i : Fin 3,
            (centerVec (X.toEuclideanLin (colVec θ.lastHidden.W 0))).ofLp i = ![1, -1, 0] i :=
          fun i ↦ by fin_cases i; exacts [hc1.1, hc1.2.1, hc1.2.2]
        rw [DeepScalarParams.forward_def, PrefixBNStack.eval_nil, Fin.sum_univ_one,
          colVec_hiddenBNLayer_forward, batchNormVec_def, hcnorm,
          show θ.wOut 0 = (1 / 4 : ℝ) from rfl, show θ.lastHidden.γ 0 = 1 from rfl,
          show θ.lastHidden.α 0 = 0 from rfl]
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, reluVec_ofLp_apply, PiLp.add_apply, zero_mul,
          add_zero, one_div]
        rw [hc' i]
        fin_cases i
        · simp [relu_eq_self_of_nonneg (inv_nonneg.mpr hs2_pos.le)]
        · simp [relu_eq_zero_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hs2_pos.le))]
        · simp
      have hdiff_sq : ‖θ.forward X - y‖ ^ 2 =
          ((1 / 4 : ℝ) * (Real.sqrt 2)⁻¹ - 1) ^ 2 + 5 := by
        rw [hfwd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [y, Real.norm_eq_abs, sq_abs]; ring
      have hreal : (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : Fin 1, |θ.wOut j| <
          3 := by
        rw [hdiff_sq, Fin.sum_univ_one]
        dsimp only [θ]; norm_num
        have hsqrt2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hlt : (9 / 16 : ℝ) < (Real.sqrt 2)⁻¹ := by
          have hsq_lt : (9 / 16 : ℝ) ^ 2 < (Real.sqrt 2)⁻¹ ^ 2 := by rw [hsqrt2]; norm_num
          nlinarith [inv_pos.mpr hs2_pos]
        nlinarith [hsqrt2]
      rw [deepGeneralLossScaledObj_def]
      dsimp only [lossFn]
      rw [← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.mpr hreal
    refine ⟨hfeas, hdual_val, ⟨θ, hθ_unit, hθ_obj⟩, ?_⟩
    have hle : deepGeneralLossScaledVal (mPrev := 1) (mLast := 1) [] X lossFn (1 / 2) ≤
        deepGeneralLossScaledObj X lossFn (1 / 2) θ := by
      rw [deepGeneralLossScaledVal_def]; exact sInf_le ⟨θ, hθ_unit, rfl⟩
    exact hle.trans_lt hθ_obj
end FixedArch

/-! ### 5. Conic Group-Lasso Attainment and Strong-Duality Engine -/
section GroupLasso
variable {n P : ℕ} {d : Fin P → ℕ}
private abbrev VecP (P : ℕ) (d : Fin P → ℕ) := (i : Fin P) → EuclideanSpace ℝ (Fin (d i))
private abbrev LinP (n P : ℕ) (d : Fin P → ℕ) :=
  (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)
/-- Conic group-lasso objective `(1/2) ‖∑_i A_i(s_i - s'_i) - y‖₂² + β ∑_i (‖s_i‖₂ + ‖s'_i‖₂)`. -/
def groupLassoObj (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (A : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (s s' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i))) : ℝ :=
  (1 / 2 : ℝ) * ‖(∑ i : Fin P, A i (s i - s' i)) - y‖ ^ 2 + β * ∑ i : Fin P, (‖s i‖ + ‖s' i‖)
lemma groupLassoObj_def (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (A : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (s s' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i))) :
    groupLassoObj y β A s s' = (1 / 2 : ℝ) * ‖(∑ i : Fin P, A i (s i - s' i)) - y‖ ^ 2 +
      β * ∑ i : Fin P, (‖s i‖ + ‖s' i‖) := by rfl
private lemma nonneg_of_forall_pos_quad {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ ε * a + (1 / 2 : ℝ) * ε ^ 2 * b) : 0 ≤ a := by
  by_contra! ha; have hden : 0 < b + 1 := by linarith
  set ε := min 1 ((-a) / (b + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hden)
  have h1 := h ε hε (min_le_left _ _)
  have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 ((-a) / (b + 1))) hb
  have hlt : (-a) / (b + 1) * b < -a := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
  nlinarith
private lemma norm_add_smul_sub_sq (yhat y z : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ‖(yhat + δ • z) - y‖ ^ 2 = ‖yhat - y‖ ^ 2 - 2 * δ * ⟪y - yhat, z⟫_ℝ + δ ^ 2 * ‖z‖ ^ 2 := by
  rw [show (yhat + δ • z) - y = (yhat - y) + δ • z by abel, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← neg_sub y yhat, inner_neg_left]; ring
/-- Global attainment of `groupLassoObj` over any product of closed sets containing `0`. -/
theorem exists_groupLassoObj_minimizer (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (A : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K : (i : Fin P) → Set (EuclideanSpace ℝ (Fin (d i)))}
    (hK0 : ∀ i, (0 : EuclideanSpace ℝ (Fin (d i))) ∈ K i) (hK_closed : ∀ i, IsClosed (K i)) :
    ∃ sStar sStar' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)),
      (∀ i, sStar i ∈ K i ∧ sStar' i ∈ K i) ∧
      ∀ s s' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)), (∀ i, s i ∈ K i ∧ s' i ∈ K i) →
        groupLassoObj y β A sStar sStar' ≤ groupLassoObj y β A s s' := by
  set R : ℝ := ‖y‖ ^ 2 / (2 * β); have hR : 0 ≤ R := by positivity
  set box : Set (VecP P d) := Set.univ.pi fun i ↦ K i ∩ Metric.closedBall 0 R
  have hbox : IsCompact box := isCompact_univ_pi fun i ↦
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d i))) R).inter_left (hK_closed i)
  have h0 : ((0 : VecP P d), (0 : VecP P d)) ∈ box ×ˢ box := by
    refine ⟨fun i _ ↦ ⟨hK0 i, ?_⟩, fun i _ ↦ ⟨hK0 i, ?_⟩⟩ <;> simp [hR]
  have hcont : Continuous (fun p : VecP P d × VecP P d ↦ groupLassoObj y β A p.1 p.2) := by
    have : ∀ i, ContinuousLinearMapClass (EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) ℝ (EuclideanSpace ℝ (Fin (d i))) (EuclideanSpace ℝ (Fin n)) :=
      fun _ ↦ { map_continuous := fun f ↦ f.continuous_of_finiteDimensional }
    simp only [groupLassoObj_def]; fun_prop
  obtain ⟨⟨sStar, sStar'⟩, hmem, hmin⟩ := (hbox.prod hbox).exists_isMinOn ⟨_, h0⟩ hcont.continuousOn
  refine ⟨sStar, sStar', fun i ↦ ⟨(hmem.1 i trivial).1, (hmem.2 i trivial).1⟩, fun s s' hf ↦ ?_⟩
  have hle0 : groupLassoObj y β A sStar sStar' ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    (isMinOn_iff.mp hmin (0, 0) h0).trans_eq (by simp [groupLassoObj_def])
  by_cases h_in : (s, s') ∈ box ×ˢ box; · exact isMinOn_iff.mp hmin (s, s') h_in
  · have hsum_gt : R < ∑ i, (‖s i‖ + ‖s' i‖) := by
      by_contra! hle
      refine h_in ⟨fun i _ ↦ ⟨(hf i).1, ?_⟩, fun i _ ↦ ⟨(hf i).2, ?_⟩⟩ <;>
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hi := Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg (s j))
          (norm_nonneg (s' j))) (Finset.mem_univ i)
        linarith [norm_nonneg (s i), norm_nonneg (s' i)]
    have hmul := mul_lt_mul_of_pos_left hsum_gt hβ
    have hβR : β * R = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by dsimp only [R]; field_simp [hβ.ne']
    refine hle0.trans ?_; rw [groupLassoObj_def]; linarith [sq_nonneg ‖(∑ i, A i (s i - s' i)) - y‖]
private lemma groupLassoObj_polar_le_of_min (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (A : LinP n P d) {K : (i : Fin P) → Set (EuclideanSpace ℝ (Fin (d i)))}
    (hK_smul : ∀ i (c : ℝ), 0 ≤ c → ∀ x ∈ K i, c • x ∈ K i)
    (hK_add : ∀ i, ∀ x ∈ K i, ∀ z ∈ K i, x + z ∈ K i) {sStar sStar' : VecP P d}
    (hStar : ∀ i, sStar i ∈ K i ∧ sStar' i ∈ K i)
    (hmin : ∀ s s' : VecP P d, (∀ i, s i ∈ K i ∧ s' i ∈ K i) →
      groupLassoObj y β A sStar sStar' ≤ groupLassoObj y β A s s')
    (i : Fin P) {h : EuclideanSpace ℝ (Fin (d i))} (hh : h ∈ K i) (hnorm : ‖h‖ ≤ 1) :
    ⟪y - ∑ j, A j (sStar j - sStar' j), A i h⟫_ℝ ≤ β := by
  classical
  set yhat := ∑ j, A j (sStar j - sStar' j); set R := ∑ j, (‖sStar j‖ + ‖sStar' j‖)
  suffices 0 ≤ β - ⟪y - yhat, A i h⟫_ℝ by linarith
  refine nonneg_of_forall_pos_quad (sq_nonneg ‖A i h‖) fun ε hε _ ↦ ?_
  let sε := Function.update sStar i (sStar i + ε • h)
  have hle := hmin sε sStar' fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa [sε] using ⟨hK_add j _ (hStar j).1 _ (hK_smul j ε hε.le h hh), (hStar j).2⟩
    · simpa [sε, hj] using hStar j
  rw [groupLassoObj_def, groupLassoObj_def] at hle
  have hpred : ∑ j, A j (sε j - sStar' j) = yhat + ε • A i h := by
    have hd : ∀ j, A j (sε j - sStar' j) =
        A j (sStar j - sStar' j) + if j = i then ε • A i h else 0 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp only [sε, Function.update_self, ↓reduceIte, add_sub_right_comm, map_add, map_smul]
      · simp [sε, hj]
    simp_rw [hd]; simp [Finset.sum_add_distrib, yhat]
  have hpen : ∑ j, (‖sε j‖ + ‖sStar' j‖) ≤ R + ε := by
    have hd : ∀ j, (‖sε j‖ + ‖sStar' j‖) - (‖sStar j‖ + ‖sStar' j‖) =
        if j = i then ‖sStar i + ε • h‖ - ‖sStar i‖ else 0 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [sε, *]
    have hdiff : ∑ j, (‖sε j‖ + ‖sStar' j‖) - R = ‖sStar i + ε • h‖ - ‖sStar i‖ := by
      dsimp only [R]; rw [← Finset.sum_sub_distrib]; simp_rw [hd]; simp
    have h1 := norm_add_le (sStar i) (ε • h); rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at h1
    linarith [mul_le_mul_of_nonneg_left hnorm hε.le]
  rw [hpred, norm_add_smul_sub_sq] at hle; linarith [mul_le_mul_of_nonneg_left hpen hβ]
/-- First-order conic optimality and strong duality at any global minimizer `(sStar, sStar')`. -/
theorem groupLassoObj_strong_duality_of_min (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (A : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K : (i : Fin P) → Set (EuclideanSpace ℝ (Fin (d i)))}
    (hK_smul : ∀ (i : Fin P) (c : ℝ), 0 ≤ c → ∀ x ∈ K i, c • x ∈ K i)
    (hK_add : ∀ (i : Fin P), ∀ x ∈ K i, ∀ z ∈ K i, x + z ∈ K i)
    {sStar sStar' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i))}
    (hStar : ∀ i, sStar i ∈ K i ∧ sStar' i ∈ K i)
    (hmin : ∀ s s' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)),
      (∀ i, s i ∈ K i ∧ s' i ∈ K i) →
        groupLassoObj y β A sStar sStar' ≤ groupLassoObj y β A s s') :
    let yhat := ∑ i : Fin P, A i (sStar i - sStar' i); let vStar := y - yhat
    scalarDualObj y vStar = groupLassoObj y β A sStar sStar' ∧
      ∀ (i : Fin P) (h : EuclideanSpace ℝ (Fin (d i))),
        h ∈ K i → ‖h‖ ≤ 1 → |⟪vStar, A i h⟫_ℝ| ≤ β := by
  dsimp only; set yhat := ∑ i, A i (sStar i - sStar' i)
  set vStar := y - yhat; set R := ∑ i, (‖sStar i‖ + ‖sStar' i‖); constructor
  · have hray : ∀ t : ℝ, 0 ≤ t →
        0 ≤ (t - 1) * (β * R - ⟪vStar, yhat⟫_ℝ) + (1 / 2 : ℝ) * (t - 1) ^ 2 * ‖yhat‖ ^ 2 := by
      intro t ht
      have hle := hmin (t • sStar) (t • sStar') fun i ↦
        ⟨hK_smul i t ht _ (hStar i).1, hK_smul i t ht _ (hStar i).2⟩
      rw [groupLassoObj_def, groupLassoObj_def] at hle
      have hp : ∑ i, A i ((t • sStar) i - (t • sStar') i) = yhat + (t - 1) • yhat := by
        rw [show yhat + (t - 1) • yhat = t • yhat by rw [sub_smul, one_smul]; abel, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, ← smul_sub, map_smul]
      have hpen : ∑ i, (‖(t • sStar) i‖ + ‖(t • sStar') i‖) = t * R := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring
      rw [hp, hpen, norm_add_smul_sub_sq] at hle; linarith
    have hD1 := nonneg_of_forall_pos_quad (sq_nonneg ‖yhat‖) fun ε hε _ ↦ by
      simpa using hray (1 + ε) (by linarith)
    have hD2 := nonneg_of_forall_pos_quad (b := ‖yhat‖ ^ 2) (a := -(β * R - ⟪vStar, yhat⟫_ℝ))
      (sq_nonneg ‖yhat‖) fun ε hε _ ↦ by linarith [hray (1 - ε) (by linarith)]
    rw [scalarDualObj_def, groupLassoObj_def]
    change -(1 / 2 : ℝ) * ‖vStar - y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 = (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 +
      β * R
    rw [show β * R = ⟪vStar, yhat⟫_ℝ by linarith, show vStar - y = -yhat by dsimp [vStar]; abel,
      norm_neg, norm_sub_rev yhat y]
    conv_lhs => rw [show y = vStar + yhat by dsimp [vStar]; abel, norm_add_sq_real]
    dsimp only [vStar]; ring
  · intro i h hh hnorm; rw [abs_le]
    refine ⟨?_, groupLassoObj_polar_le_of_min y hβ A hK_smul hK_add hStar hmin i hh hnorm⟩
    have hswap : ∀ s s' : VecP P d,
        groupLassoObj y β (fun j ↦ -A j) s' s = groupLassoObj y β A s s' := fun s s' ↦ by
      simp only [groupLassoObj_def, LinearMap.neg_apply, ← map_neg, neg_sub, add_comm ‖s' _‖]
    have hneg := groupLassoObj_polar_le_of_min y hβ (fun j ↦ -A j) hK_smul hK_add
      (fun j ↦ ⟨(hStar j).2, (hStar j).1⟩)
      (fun s s' hf ↦ by rw [hswap, hswap]; exact hmin s' s fun j ↦ ⟨(hf j).2, (hf j).1⟩) i hh hnorm
    simp only [LinearMap.neg_apply, inner_neg_right] at hneg
    simp only [← map_neg, neg_sub] at hneg; dsimp only [vStar, yhat]; linarith
/-- Combined conic group-lasso attainment and strong-duality theorem for `0 < β`. -/
theorem exists_groupLassoObj_strong_duality (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (A : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K : (i : Fin P) → Set (EuclideanSpace ℝ (Fin (d i)))}
    (hK0 : ∀ i, (0 : EuclideanSpace ℝ (Fin (d i))) ∈ K i) (hK_closed : ∀ i, IsClosed (K i))
    (hK_smul : ∀ (i : Fin P) (c : ℝ), 0 ≤ c → ∀ x ∈ K i, c • x ∈ K i)
    (hK_add : ∀ (i : Fin P), ∀ x ∈ K i, ∀ z ∈ K i, x + z ∈ K i) :
    ∃ sStar sStar' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)),
      (∀ i, sStar i ∈ K i ∧ sStar' i ∈ K i) ∧
      (∀ s s' : (i : Fin P) → EuclideanSpace ℝ (Fin (d i)), (∀ i, s i ∈ K i ∧ s' i ∈ K i) →
        groupLassoObj y β A sStar sStar' ≤ groupLassoObj y β A s s') ∧
      scalarDualObj y (y - ∑ i : Fin P, A i (sStar i - sStar' i)) =
        groupLassoObj y β A sStar sStar' ∧
      ∀ (i : Fin P) (h : EuclideanSpace ℝ (Fin (d i))),
        h ∈ K i → ‖h‖ ≤ 1 → |⟪y - ∑ j : Fin P, A j (sStar j - sStar' j), A i h⟫_ℝ| ≤ β := by
  obtain ⟨sStar, sStar', hStar, hmin⟩ := exists_groupLassoObj_minimizer y hβ A hK0 hK_closed
  obtain ⟨hdual, hpolar⟩ :=
    groupLassoObj_strong_duality_of_min y hβ.le A hK_smul hK_add hStar hmin
  exact ⟨sStar, sStar', hStar, hmin, hdual, hpolar⟩
end GroupLasso
end Papers.arxiv_2103_01499
