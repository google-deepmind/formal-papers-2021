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

public import Papers.arxiv_2106_16225.HessianSpectra
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Multi-Layer Homogeneous Nonlinear Outer-Product Hessian Rank Bounds (Fact 11)

This module formalizes the multi-layer generalization of Theorem 9 (Section 7.1,
`main.tex:528-532`, Fact 11) of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into
Structure and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean
axioms: for any $L$-layer ($1 \le L$) feedforward network `N : NonlinearDNN L M` with
$1$-homogeneous activations $\sigma_l(z) = \sigma'_l(z) z$, both the empirical and population
outer-product Hessians satisfy
$$\mathrm{rank}(H_o) \le p - M_1 (d - r) - \sum_{i=1}^{L-1} M_i,$$
via explicit construction of $M_1(d - r) + \sum_{i=1}^{L-1} M_i$ linearly independent flat
directions in the parameter nullspace of the network Jacobian.

## Main declarations

- `Papers.arxiv_2106_16225.NonlinearDNN.rank_empiricalOuterHessian_le`,
  `Papers.arxiv_2106_16225.NonlinearDNN.finrank_ker_populationOuterHessian_ge`,
  `Papers.arxiv_2106_16225.NonlinearDNN.rank_populationOuterHessian_le`.
- `Papers.arxiv_2106_16225.exists_joint_multiLayer_relu_hessian_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix Filter MeasureTheory
open scoped Kronecker Matrix.Norms.Elementwise

private lemma empiricalOuterHessian_eq_datasetJacobian {L S : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    N.empiricalOuterHessian X =
      (1 / (S : ℝ)) • ((N.datasetJacobian X)ᵀ * N.datasetJacobian X) := by
  rw [NonlinearDNN.empiricalOuterHessian_def]
  congr 1
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, NonlinearDNN.datasetJacobian_apply]

private lemma matrix_integral_eq_of_pi' {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    (μ : Measure α) (A : α → Matrix m n ℝ) :
    ∫ x, A x ∂μ = Matrix.of (∫ x, (fun i j ↦ A x i j) ∂μ) := by
  ext i j
  exact (congr_fun (congr_fun (((Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv :
    (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ).integral_comp_comm (fun x i' j' ↦ A x i' j')) i) j).symm

private lemma forwardAct_eq_zero_of_isZero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    {j₀ : Fin (L + 1)} {x : Fin (M 0) → ℝ} (hx0 : N.forwardAct j₀ x = 0)
    (j : Fin (L + 1)) (hjj : j₀ ≤ j) : N.forwardAct j x = 0 := by
  rcases j₀ with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hjj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjj
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
    have hbk : a + k < L + 1 := Nat.lt_of_succ_lt hb
    have hle : (⟨a, ha⟩ : Fin (L + 1)) ≤ ⟨a + k, hbk⟩ := Nat.le_add_right a k
    let l : Fin L := ⟨a + k, Nat.lt_of_succ_lt_succ hb⟩
    have hprev : N.forwardAct l.castSucc x = 0 := ih hbk hle
    change N.forwardAct l.succ x = 0
    rw [N.forwardAct_succ l x]
    have h0 : N.act l 0 = 0 := by rw [hact l 0, mul_zero]
    ext i
    simp [NonlinearDNN.layerMap_apply, hprev, h0]

private lemma nonlinearFullJacobian_eq_zero_of_width_zero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    {j₀ : Fin (L + 1)} (hM0 : M j₀ = 0) (x : Fin (M 0) → ℝ) :
    N.nonlinearFullJacobian x = 0 := by
  have hx0 : N.forwardAct j₀ x = 0 := funext fun i ↦ Fin.elim0 (hM0 ▸ i)
  ext c ⟨k, ab⟩
  rcases ab with ⟨ik, jk⟩
  rw [NonlinearDNN.nonlinearFullJacobian_apply]
  simp only [NonlinearDNN.nonlinearLayerJacobian_def, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Matrix.mul_apply]
  rcases le_or_gt j₀ k.castSucc with hjk | hkj
  · have hfk : N.forwardAct k.castSucc x = 0 :=
    forwardAct_eq_zero_of_isZero N hact hx0 k.castSucc hjk
    simp [hfk]
  · have hkj' : k.succ ≤ j₀ := hkj
    have hsuf0 : (N.jacobianLinearNet x).suffixChain k = 0 := by
      rw [DeepLinearNet.suffixChain_def,
        ← (N.jacobianLinearNet x).weightChainFwd_mul hkj' (Fin.le_last j₀)]
      ext a b
      simp [Matrix.mul_apply, hM0]
    simp [hsuf0]

private lemma nonlinearFullJacobian_eq_zero_of_zero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l)) :
    N.nonlinearFullJacobian (0 : Fin (M 0) → ℝ) = 0 := by
  ext c ⟨k, ab⟩
  rcases ab with ⟨ik, jk⟩
  have hf0 : N.forwardAct k.castSucc (0 : Fin (M 0) → ℝ) = 0 :=
    forwardAct_eq_zero_of_isZero N hact (N.forwardAct_zero 0) k.castSucc (Fin.zero_le _)
  rw [NonlinearDNN.nonlinearFullJacobian_apply]
  simp [hf0]

private noncomputable def activeOutputUnits {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M) :
    (b : ℕ) → (hb : b < L + 1) → Finset (Fin (M ⟨b, hb⟩))
  | b, hb =>
    if h : b = L then
      by subst h; exact Finset.univ
    else
      let b' : ℕ := b + 1
      have hb' : b' < L + 1 := by omega
      let l : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb'⟩
      Finset.univ.filter fun i : Fin (M ⟨b, hb⟩) ↦
        ∃ a ∈ activeOutputUnits N b' hb', N.weights l a i ≠ 0
termination_by b => L - b

private lemma activeOutputUnits_last {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M) :
    activeOutputUnits N L (Nat.lt_succ_self L) = Finset.univ := by
  rw [activeOutputUnits]; simp

private lemma activeOutputUnits_lt {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    {b : ℕ} (hb : b < L) :
    activeOutputUnits N b (Nat.lt_succ_of_lt hb) =
      Finset.univ.filter fun i : Fin (M ⟨b, Nat.lt_succ_of_lt hb⟩) ↦
        ∃ a ∈ activeOutputUnits N (b + 1) (Nat.succ_lt_succ hb),
          N.weights ⟨b, hb⟩ a i ≠ 0 := by
  conv_lhs => rw [activeOutputUnits]
  simp [Nat.ne_of_lt hb]

private lemma suffixChain_eq_zero_of_not_mem_activeOutputUnits {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) :
    ∀ (d b : ℕ) (hd : b + d = L) (hb : b < L + 1) (c : Fin (M (Fin.last L)))
      (i : Fin (M ⟨b, hb⟩)),
      i ∉ activeOutputUnits N b hb →
      (N.jacobianLinearNet x).weightChainFwd (Fin.last L) ⟨b, hb⟩ (by change b ≤ L; omega) c i = 0
  | 0, b, hd, hb, c, i, hi => by
    obtain rfl : L = b := by omega
    rw [activeOutputUnits_last] at hi
    exact absurd (Finset.mem_univ i) hi
  | d + 1, b, hd, hb, c, i, hi => by
    have hbL : b < L := by omega
    let l : Fin L := ⟨b, hbL⟩
    have hle : l.succ ≤ Fin.last L := by change b + 1 ≤ L; omega
    have hmul := congr_fun (congr_fun
      ((N.jacobianLinearNet x).weightChainFwd_succ_right l hle) c) i
    change (N.jacobianLinearNet x).weightChainFwd (Fin.last L) ⟨b, hb⟩ _ c i = _ at hmul
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ activeOutputUnits N (b + 1) (Nat.succ_lt_succ hbL)
    · have hw0 : N.weights l a i = 0 := by
        by_contra hne
        rw [activeOutputUnits_lt N hbL, Finset.mem_filter] at hi
        exact hi ⟨Finset.mem_univ i, a, ha, hne⟩
      have helem : (N.jacobianLinearNet x).weights l a i = 0 := by
        change (N.actDerivDiag l x * N.weights l) a i = 0
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [hw0]
        · intro j _ hj
          simp [NonlinearDNN.actDerivDiag_apply, hj.symm]
        · intro ha_mem
          exact absurd (Finset.mem_univ a) ha_mem
      rw [helem, mul_zero]
    · have ih := suffixChain_eq_zero_of_not_mem_activeOutputUnits N x d (b + 1)
        (by omega) (Nat.succ_lt_succ hbL) c a ha
      change (N.jacobianLinearNet x).weightChainFwd (Fin.last L) l.succ hle c a = 0 at ih
      rw [ih, zero_mul]

private lemma nonlinearLayerJacobian_vecMulVec_eq_zero_of_not_mem {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) (l : Fin L) {i : Fin (M l.succ)}
    (hi : i ∉ activeOutputUnits N (l.1 + 1) (Nat.succ_lt_succ l.2))
    (u : Fin (M l.castSucc) → ℝ) :
    N.nonlinearLayerJacobian l x *ᵥ vecRow (Matrix.vecMulVec (Pi.single i 1) u) = 0 := by
  rw [N.nonlinearLayerJacobian_mulVec_vecRow]
  ext c
  have hsuf : (N.jacobianLinearNet x).suffixChain l c i = 0 :=
    suffixChain_eq_zero_of_not_mem_activeOutputUnits N x (L - (l.1 + 1)) (l.1 + 1)
      (by omega) (Nat.succ_lt_succ l.2) c i hi
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, NonlinearDNN.actDerivDiag_apply,
    Matrix.vecMulVec_apply, Pi.single_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_single j]
    · simp [hsuf]
    · intro a _ ha
      simp [ha]
    · intro hi_mem
      exact absurd (Finset.mem_univ j) hi_mem
  · simp [hj]

private lemma nonlinearFullJacobian_layer_mulVec {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) (l : Fin L)
    (A : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ)
    (v : ParamIdx L M → ℝ)
    (hv : ∀ (k : Fin L) (ij : Fin (M k.succ) × Fin (M k.castSucc)),
      v ⟨k, ij⟩ = if hk : k = l then vecRow A (hk ▸ ij) else 0) :
    N.nonlinearFullJacobian x *ᵥ v = N.nonlinearLayerJacobian l x *ᵥ vecRow A := by
  ext c
  simp only [Matrix.mulVec, dotProduct, NonlinearDNN.nonlinearFullJacobian_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hv l ij, dite_eq_left rfl]
  · intro k _ hk
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    rw [hv k ij, dite_eq_right hk, mul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

private def neuronScalingParam {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    (l : Fin (L - 1)) (i : Fin (M ⟨l.1 + 1, by omega⟩)) : ParamIdx L M → ℝ :=
  fun p ↦
    if p.1.1 = l.1 then
      if p.2.1.1 = i.1 then N.weights p.1 p.2.1 p.2.2 else 0
    else if p.1.1 = l.1 + 1 then
      if p.2.2.1 = i.1 then -N.weights p.1 p.2.1 p.2.2 else 0
    else 0

private lemma nonlinearFullJacobian_mulVec_neuronScalingParam {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    (l : Fin (L - 1)) (i : Fin (M ⟨l.1 + 1, by omega⟩)) (x : Fin (M 0) → ℝ) :
    N.nonlinearFullJacobian x *ᵥ neuronScalingParam N l i = 0 := by
  let l₀ : Fin L := ⟨l.1, by omega⟩
  let l₁ : Fin L := ⟨l.1 + 1, by omega⟩
  have hlt : l₀ < l₁ := Nat.lt_succ_self l.1
  have hne : l₁ ≠ l₀ := ne_of_gt hlt
  let i₀ : Fin (M l₀.succ) := ⟨i.1, i.2⟩
  let i₁ : Fin (M l₁.castSucc) := ⟨i.1, i.2⟩
  have hsplit : ∀ v : ParamIdx L M → ℝ,
      N.nonlinearFullJacobian x *ᵥ v =
        ∑ k : Fin L, N.nonlinearLayerJacobian k x *ᵥ fun ij ↦ v ⟨k, ij⟩ := fun v ↦ by
    ext c
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply,
      NonlinearDNN.nonlinearFullJacobian_apply]
    rw [Fintype.sum_sigma]
  rw [hsplit, ← Finset.sum_erase_add (s := Finset.univ) (a := l₁) _ (Finset.mem_univ l₁),
    ← Finset.sum_erase_add (s := Finset.univ.erase l₁) (a := l₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l₀⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase l₁).erase l₀,
      N.nonlinearLayerJacobian k x *ᵥ (fun ij ↦ neuronScalingParam N l i ⟨k, ij⟩) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k.1 ≠ l.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hk1 : k.1 ≠ l.1 + 1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
    have hv0 : (fun ij ↦ neuronScalingParam N l i ⟨k, ij⟩) = 0 := by
      ext ij; simp [neuronScalingParam, hk0, hk1]
    rw [hv0, Matrix.mulVec_zero]
  rw [hrest, zero_add]
  have hv₀ : (fun ij ↦ neuronScalingParam N l i ⟨l₀, ij⟩) =
      vecRow (Matrix.vecMulVec (Pi.single i₀ 1) (fun j ↦ N.weights l₀ i₀ j)) := by
    ext ⟨a, b⟩
    simp only [neuronScalingParam, l₀, ↓reduceIte, vecRow_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, Fin.ext_iff]
    by_cases ha : a = i₀
    · subst ha; simp [i₀]
    · have ha1 : a.1 ≠ i.1 := fun h ↦ ha (Fin.ext h)
      simp [ha1, i₀]
  have hv₁ : (fun ij ↦ neuronScalingParam N l i ⟨l₁, ij⟩) =
      -vecRow (Matrix.vecMulVec (fun a ↦ N.weights l₁ a i₁) (Pi.single i₁ 1)) := by
    ext ⟨a, b⟩
    have hne1 : l₁.1 ≠ l.1 := by simp [l₁]
    simp only [neuronScalingParam, hne1, ↓reduceIte, l₁, Pi.neg_apply, vecRow_apply,
      Matrix.vecMulVec_apply, Pi.single_apply, Fin.ext_iff]
    by_cases hb : b = i₁
    · subst hb; simp [i₁]
    · have hb1 : b.1 ≠ i.1 := fun h ↦ hb (Fin.ext h)
      simp [hb1, i₁]
  rw [hv₀, hv₁, Matrix.mulVec_neg, N.nonlinearLayerJacobian_mulVec_vecRow,
    N.nonlinearLayerJacobian_mulVec_vecRow, add_neg_eq_zero]
  have h01 : l₀.succ = l₁.castSucc := Fin.ext rfl
  have hsuf : ∀ (c : Fin (M (Fin.last L))) (b : Fin (M l₀.succ)),
      (N.jacobianLinearNet x).suffixChain l₀ c b =
        ((N.jacobianLinearNet x).suffixChain l₁ * N.elemJacobian l₁ x) c ⟨b.1, h01 ▸ b.2⟩ := by
    intro c b
    have hcongr : ∀ (i₁' i₂' : Fin (L + 1)) (h12 : i₁' = i₂')
        (h₁ : i₁' ≤ Fin.last L) (h₂ : i₂' ≤ Fin.last L) (b' : Fin (M i₁')),
        (N.jacobianLinearNet x).weightChainFwd (Fin.last L) i₁' h₁ c b' =
          (N.jacobianLinearNet x).weightChainFwd (Fin.last L) i₂' h₂ c
            ⟨b'.1, h12 ▸ b'.2⟩ := by
      rintro i₁' _ rfl _ _ _; rfl
    rw [DeepLinearNet.suffixChain_def,
      hcongr l₀.succ l₁.castSucc h01 (Fin.le_last _) (Fin.le_last l₁.castSucc) b,
      (N.jacobianLinearNet x).weightChainFwd_succ_right l₁ (Fin.le_last l₁.succ)]
    rfl
  ext c
  have hact_i₀ : N.actDeriv l₀ ((N.weights l₀ *ᵥ N.forwardAct l₀.castSucc x) i₀) *
      (N.weights l₀ *ᵥ N.forwardAct l₀.castSucc x) i₀ = N.forwardAct l₀.succ x i₀ := by
    rw [N.forwardAct_succ l₀ x, NonlinearDNN.layerMap_apply]
    exact (hact l₀ _).symm
  have hleft : (((N.jacobianLinearNet x).suffixChain l₀ * N.actDerivDiag l₀ x) *ᵥ
      (Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (fun j ↦ N.weights l₀ i₀ j) *ᵥ
        N.forwardAct l₀.castSucc x)) c =
      (N.jacobianLinearNet x).suffixChain l₀ c i₀ * N.forwardAct l₀.succ x i₀ := by
    have hvec1 : (Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (fun j ↦ N.weights l₀ i₀ j) *ᵥ
        N.forwardAct l₀.castSucc x) =
        fun b ↦ if b = i₀ then N.weights l₀ i₀ ⬝ᵥ N.forwardAct l₀.castSucc x else 0 := by
      ext b
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases hb : b = i₀
      · subst hb; simp
      · simp [hb]
    rw [hvec1, ← Matrix.mulVec_mulVec]
    have hvec2 : (N.actDerivDiag l₀ x *ᵥ
        fun b ↦ if b = i₀ then N.weights l₀ i₀ ⬝ᵥ N.forwardAct l₀.castSucc x else 0) =
        fun b ↦ if b = i₀ then N.forwardAct l₀.succ x i₀ else 0 := by
      ext b
      rw [NonlinearDNN.actDerivDiag_def, Matrix.mulVec_diagonal]
      by_cases hb : b = i₀
      · subst hb
        simp only [↓reduceIte]
        simpa [Matrix.mulVec, dotProduct] using hact_i₀
      · simp [hb]
    rw [hvec2, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  have hright : (((N.jacobianLinearNet x).suffixChain l₁ * N.actDerivDiag l₁ x) *ᵥ
      (Matrix.vecMulVec (fun a ↦ N.weights l₁ a i₁) (Pi.single i₁ (1 : ℝ)) *ᵥ
        N.forwardAct l₁.castSucc x)) c =
      ((N.jacobianLinearNet x).suffixChain l₁ * N.elemJacobian l₁ x) c i₁ *
        N.forwardAct l₁.castSucc x i₁ := by
    have hvec1 : (Matrix.vecMulVec (fun a ↦ N.weights l₁ a i₁) (Pi.single i₁ (1 : ℝ)) *ᵥ
        N.forwardAct l₁.castSucc x) =
        fun a ↦ N.weights l₁ a i₁ * N.forwardAct l₁.castSucc x i₁ := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi1; exact absurd (Finset.mem_univ i₁) hi1
    rw [hvec1, ← Matrix.mulVec_mulVec]
    have hvec2 : (N.actDerivDiag l₁ x *ᵥ
        fun a ↦ N.weights l₁ a i₁ * N.forwardAct l₁.castSucc x i₁) =
        fun a ↦ (N.elemJacobian l₁ x a i₁) * N.forwardAct l₁.castSucc x i₁ := by
      ext a
      rw [NonlinearDNN.actDerivDiag_def, Matrix.mulVec_diagonal, NonlinearDNN.elemJacobian_def,
        NonlinearDNN.actDerivDiag_def, Matrix.diagonal_mul, mul_assoc]
    rw [hvec2, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  change (((N.jacobianLinearNet x).suffixChain l₀ * N.actDerivDiag l₀ x) *ᵥ
      (Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (fun j ↦ N.weights l₀ i₀ j) *ᵥ
        N.forwardAct l₀.castSucc x)) c =
      (((N.jacobianLinearNet x).suffixChain l₁ * N.actDerivDiag l₁ x) *ᵥ
      (Matrix.vecMulVec (fun a ↦ N.weights l₁ a i₁) (Pi.single i₁ (1 : ℝ)) *ᵥ
        N.forwardAct l₁.castSucc x)) c
  rw [hleft, hright, hsuf c i₀]
  rfl

private def kerSubspaceOn {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    (U : Submodule ℝ (Fin (M 0) → ℝ)) : Submodule ℝ (ParamIdx L M → ℝ) where
  carrier := {v | ∀ x ∈ U, N.nonlinearFullJacobian x *ᵥ v = 0}
  zero_mem' x _ := Matrix.mulVec_zero _
  add_mem' hv hw x hx := by rw [Matrix.mulVec_add, hv x hx, hw x hx, add_zero]
  smul_mem' c v hv x hx := by rw [Matrix.mulVec_smul, hv x hx, smul_zero]

private lemma succ_lt_add_one {L : ℕ} (l : Fin (L - 1)) : l.1 + 1 < L + 1 := by omega

private lemma succ_lt_add_one_of_lt {L m : ℕ} (hm : m < L - 1) : m + 1 < L + 1 := by omega

private lemma finrank_kerSubspaceOn_ge {L : ℕ} (hL : 1 ≤ L) {M : Fin (L + 1) → ℕ}
    (hM : ∀ j : Fin (L + 1), 0 < M j) (N : NonlinearDNN L M)
    (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    (U : Submodule ℝ (Fin (M 0) → ℝ)) :
    M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - Module.finrank ℝ U) + totalHiddenNeurons L M ≤
      Module.finrank ℝ (kerSubspaceOn N U) := by
  let l0 : Fin L := ⟨0, hL⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ U) with hr0 | hr_pos
  · have hU : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have htop : kerSubspaceOn N U = ⊤ := by
      rw [eq_top_iff]; intro v _ x hx
      have hx0 : x = 0 := by simpa [hU] using hx
      rw [hx0, nonlinearFullJacobian_eq_zero_of_zero N hact, Matrix.zero_mulVec]
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_paramIdx, hr0, Nat.sub_zero]
    rw [totalParams_def, ← Finset.sum_erase_add (s := Finset.univ) (a := l0) _ (Finset.mem_univ l0)]
    have hl0_mul : M l0.succ * M l0.castSucc = M ⟨1, Nat.succ_lt_succ hL⟩ * M 0 := rfl
    rw [hl0_mul, add_comm]
    refine Nat.add_le_add_right ?_ _
    rcases L with _ | L'; · omega
    let g : Fin L' ↪ Fin (L' + 1) :=
      ⟨fun k ↦ ⟨k.1 + 1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h))⟩
    have hsub : Finset.univ.map g ⊆ Finset.univ.erase l0 := by
      intro l hl
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hl
      exact Finset.mem_erase.mpr ⟨fun h ↦ Nat.succ_ne_zero k.1 (congrArg Fin.val h),
        Finset.mem_univ _⟩
    calc totalHiddenNeurons (L' + 1) M
        = ∑ k : Fin L', 1 * M ⟨k.1 + 1, by omega⟩ := by
          simp [totalHiddenNeurons_def]
      _ ≤ ∑ k : Fin L', M (g k).succ * M (g k).castSucc := by
          refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (hM _)
      _ = ∑ l ∈ Finset.univ.map g, M l.succ * M l.castSucc :=
          (Finset.sum_map Finset.univ g fun l ↦ M l.succ * M l.castSucc).symm
      _ ≤ ∑ l ∈ Finset.univ.erase l0, M l.succ * M l.castSucc :=
          Finset.sum_le_sum_of_subset hsub
  · let bU := Module.finBasis ℝ U
    let T : (Fin (M 0) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ) :=
      { toFun := fun u k ↦ u ⬝ᵥ (bU k : Fin (M 0) → ℝ)
        map_add' := fun u v ↦ by ext k; exact add_dotProduct u v _
        map_smul' := fun c u ↦ by ext k; exact smul_dotProduct c u _ }
    have hkerT_iff : ∀ u : Fin (M 0) → ℝ, u ∈ LinearMap.ker T ↔ ∀ x ∈ U, u ⬝ᵥ x = 0 := by
      intro u
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, T, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun hu x hx ↦ ?_, fun hu k ↦ hu (bU k) (bU k).2⟩
      have hrepr : ∑ k, bU.repr ⟨x, hx⟩ k • (bU k : Fin (M 0) → ℝ) = x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (bU.sum_repr ⟨x, hx⟩)
      rw [← hrepr, dotProduct_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [dotProduct_smul, hu k, smul_zero]
    have hdim_kerT : M 0 - Module.finrank ℝ U ≤ Module.finrank ℝ (LinearMap.ker T) := by
      have h1 := T.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ U := by
        simpa using Submodule.finrank_le (LinearMap.range T)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      omega
    let uStar : Fin (M 0) → ℝ := (bU ⟨0, hr_pos⟩ : Fin (M 0) → ℝ)
    have huStar_not_mem : uStar ∉ LinearMap.ker T := by
      intro hu
      have h0 : uStar ⬝ᵥ uStar = 0 := (hkerT_iff uStar).mp hu uStar (bU ⟨0, hr_pos⟩).2
      have hzero : uStar = 0 := funext fun j ↦ sq_eq_zero_iff.mp (le_antisymm
        (calc uStar j ^ 2 = uStar j * uStar j := sq (uStar j)
          _ ≤ ∑ i : Fin (M 0), uStar i * uStar i :=
              Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (uStar i)) (Finset.mem_univ j)
          _ = 0 := h0)
        (sq_nonneg (uStar j)))
      exact (bU.ne_zero ⟨0, hr_pos⟩) (Subtype.ext hzero)
    let bOrth := Module.finBasis ℝ (LinearMap.ker T)
    let uOrth : Fin (M 0 - Module.finrank ℝ U) → Fin (M 0) → ℝ :=
      fun k ↦ (bOrth ⟨k.1, lt_of_lt_of_le k.2 hdim_kerT⟩ : Fin (M 0) → ℝ)
    have huOrth_mem : ∀ k, uOrth k ∈ LinearMap.ker T :=
      fun k ↦ (bOrth ⟨k.1, lt_of_lt_of_le k.2 hdim_kerT⟩).2
    let Idx := (Fin (M ⟨1, Nat.succ_lt_succ hL⟩) × Fin (M 0 - Module.finrank ℝ U)) ⊕
      (Σ l : Fin (L - 1), Fin (M ⟨l.1 + 1, succ_lt_add_one l⟩))
    have hcard : Fintype.card Idx =
        M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - Module.finrank ℝ U) + totalHiddenNeurons L M := by
      simp [Idx, totalHiddenNeurons_def]
    let vec : Idx → ParamIdx L M → ℝ := fun idx ↦ match idx with
      | Sum.inl (i, k) => fun p ↦
        if h0 : p.1.1 = 0 then
          if p.2.1.1 = i.1 then
            uOrth k ⟨p.2.2.1, by
              have hb := p.2.2.2
              have hcast : p.1.castSucc = 0 := Fin.ext h0
              exact hcast ▸ hb⟩
          else 0
        else 0
      | Sum.inr ⟨l, i⟩ =>
        if _ : i ∈ activeOutputUnits N (l.1 + 1) (succ_lt_add_one l) then
          neuronScalingParam N l i
        else
          fun p ↦
            if hp1 : p.1.1 = l.1 then
              if p.2.1.1 = i.1 then
                if h0 : l.1 = 0 then uStar ⟨p.2.2.1, by
                  have hb := p.2.2.2
                  have hcast : p.1.castSucc = 0 := Fin.ext (hp1.trans h0)
                  exact hcast ▸ hb⟩
                else if p.2.2.1 = 0 then 1 else 0
              else 0
            else 0
    have hvec_pos : ∀ (l : Fin (L - 1)) (i : Fin (M ⟨l.1 + 1, succ_lt_add_one l⟩)),
        i ∈ activeOutputUnits N (l.1 + 1) (succ_lt_add_one l) →
        vec (Sum.inr ⟨l, i⟩) = neuronScalingParam N l i := fun l i hi ↦ by
      dsimp only [vec]; exact dite_eq_left hi
    have hvec_neg : ∀ (l : Fin (L - 1)) (i : Fin (M ⟨l.1 + 1, succ_lt_add_one l⟩)),
        i ∉ activeOutputUnits N (l.1 + 1) (succ_lt_add_one l) →
        vec (Sum.inr ⟨l, i⟩) = fun p ↦
          if hp1 : p.1.1 = l.1 then
            if p.2.1.1 = i.1 then
              if h0 : l.1 = 0 then uStar ⟨p.2.2.1, by
                have hb := p.2.2.2
                have hcast : p.1.castSucc = 0 := Fin.ext (hp1.trans h0)
                exact hcast ▸ hb⟩
              else if p.2.2.1 = 0 then 1 else 0
            else 0
          else 0 := fun l i hi ↦ by
      dsimp only [vec]; exact dite_eq_right hi
    have hmem : ∀ idx : Idx, vec idx ∈ kerSubspaceOn N U := by
      rintro (⟨i, k⟩ | ⟨l, i⟩) x hx
      · let i_l0 : Fin (M l0.succ) := ⟨i.1, i.2⟩
        let e_i : Fin (M l0.succ) → ℝ := Pi.single i_l0 1
        let A : Matrix (Fin (M l0.succ)) (Fin (M l0.castSucc)) ℝ :=
          Matrix.vecMulVec e_i (uOrth k)
        have hv : ∀ (m : Fin L) (ij : Fin (M m.succ) × Fin (M m.castSucc)),
            vec (Sum.inl (i, k)) ⟨m, ij⟩ = if hm : m = l0 then vecRow A (hm ▸ ij) else 0 := by
          intro m ⟨a, b⟩
          rcases eq_or_ne m l0 with rfl | hm
          · rw [dite_eq_left rfl]
            have hA : vecRow A (a, b) = e_i a * uOrth k b := by
              rw [vecRow_apply]; exact Matrix.vecMulVec_apply e_i (uOrth k) a b
            rw [hA]
            dsimp only [vec, l0, e_i]
            rw [dite_eq_left rfl, Pi.single_apply]
            by_cases ha : a = i_l0
            · subst ha; simp [i_l0]; rfl
            · have ha1 : a.1 ≠ i.1 := fun h ↦ ha (Fin.ext h)
              simp [ha, ha1]
          · rw [dite_eq_right hm]
            have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
            simp [vec, hm0]
        rw [nonlinearFullJacobian_layer_mulVec N x l0 A _ hv,
          N.nonlinearLayerJacobian_mulVec_vecRow]
        have hdot : uOrth k ⬝ᵥ N.forwardAct l0.castSucc x = 0 := by
          have hx' : N.forwardAct l0.castSucc x = x := N.forwardAct_zero x
          rw [hx']
          exact (hkerT_iff (uOrth k)).mp (huOrth_mem k) x hx
        have hA_mul : A *ᵥ N.forwardAct l0.castSucc x = 0 := by
          ext a
          simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply]
          calc ∑ j, (e_i a * uOrth k j) * N.forwardAct l0.castSucc x j
              = e_i a * (uOrth k ⬝ᵥ N.forwardAct l0.castSucc x) := by
                simp only [dotProduct, mul_assoc, ← Finset.mul_sum]
            _ = 0 := by rw [hdot, mul_zero]
        rw [hA_mul, Matrix.mulVec_zero]
      · by_cases hi : i ∈ activeOutputUnits N (l.1 + 1) (succ_lt_add_one l)
        · rw [hvec_pos l i hi]
          exact nonlinearFullJacobian_mulVec_neuronScalingParam N hact l i x
        · let lk : Fin L := ⟨l.1, by omega⟩
          let u : Fin (M lk.castSucc) → ℝ := fun j ↦
            if h0 : l.1 = 0 then uStar ⟨j.1, by
              have hj := j.2
              have hcast : lk.castSucc = 0 := Fin.ext (by simp [lk, h0])
              exact hcast ▸ hj⟩
            else if j.1 = 0 then 1 else 0
          let A : Matrix (Fin (M lk.succ)) (Fin (M lk.castSucc)) ℝ :=
            Matrix.vecMulVec (Pi.single (⟨i.1, i.2⟩ : Fin (M lk.succ)) (1 : ℝ)) u
          have hv : ∀ (m : Fin L) (ij : Fin (M m.succ) × Fin (M m.castSucc)),
              vec (Sum.inr ⟨l, i⟩) ⟨m, ij⟩ =
                if hm : m = lk then vecRow A (hm ▸ ij) else 0 := by
            rw [hvec_neg l i hi]
            intro m ⟨a, b⟩
            rcases eq_or_ne m lk with rfl | hm
            · rw [dite_eq_left rfl]
              simp only [↓reduceDIte, lk, vecRow_apply]
              by_cases ha : a.1 = i.1 <;>
                simp [A, u, Matrix.vecMulVec_apply, Pi.single_apply, Fin.ext_iff, ha]
            · rw [dite_eq_right hm]
              have hml : m.1 ≠ l.1 := fun h ↦ hm (Fin.ext h)
              simp [hml]
          rw [nonlinearFullJacobian_layer_mulVec N x lk A _ hv]
          exact nonlinearLayerJacobian_vecMulVec_eq_zero_of_not_mem N x lk hi u
    let φ : Idx → kerSubspaceOn N U := fun idx ↦ ⟨vec idx, hmem idx⟩
    have hli : LinearIndependent ℝ φ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hvec : ∑ idx : Idx, c idx • vec idx = 0 := by
        ext p
        have hp := congr_fun (congrArg Subtype.val hc) p
        simpa [φ] using hp
      have hβ_act : ∀ (d m : ℕ) (hm : m < L - 1) (hd : (L - 1) - m = d)
          (i : Fin (M ⟨m + 1, succ_lt_add_one_of_lt hm⟩)),
          i ∈ activeOutputUnits N (m + 1) (succ_lt_add_one_of_lt hm) →
          c (Sum.inr ⟨⟨m, hm⟩, i⟩) = 0 := by
        intro d
        induction d with
        | zero =>
          intro m hm hd
          omega
        | succ d ih =>
          intro m hm hd i hi
          have hi_act := hi
          rw [activeOutputUnits_lt N (by omega : m + 1 < L), Finset.mem_filter] at hi_act
          obtain ⟨_, a, ha_act, hwa_ne⟩ := hi_act
          let l₁ : Fin L := ⟨m + 1, by omega⟩
          let p : ParamIdx L M := ⟨l₁, (⟨a.1, a.2⟩, ⟨i.1, i.2⟩)⟩
          have hp_sum := congr_fun hvec p
          rw [Finset.sum_apply, Pi.zero_apply] at hp_sum
          simp only [Pi.smul_apply, smul_eq_mul] at hp_sum
          have hsingle : (∑ idx : Idx, c idx * vec idx p) =
              c (Sum.inr ⟨⟨m, hm⟩, i⟩) * (-N.weights l₁ ⟨a.1, a.2⟩ ⟨i.1, i.2⟩) := by
            rw [Finset.sum_eq_single (Sum.inr ⟨⟨m, hm⟩, i⟩)]
            · rw [hvec_pos ⟨m, hm⟩ i hi]
              simp [neuronScalingParam, p, l₁]
            · rintro (⟨i', k'⟩ | ⟨l', i'⟩) _ hidx
              · have hne0 : (l₁.1 : ℕ) ≠ 0 := by simp [l₁]
                simp [vec, p, hne0]
              · by_cases hi' : i' ∈ activeOutputUnits N (l'.1 + 1) (succ_lt_add_one l')
                · by_cases hl'0 : l'.1 = m + 1
                  · have hm'_lt : l'.1 < L - 1 := l'.2
                    have hih := ih l'.1 hm'_lt (by omega) i' hi'
                    rw [hih, zero_mul]
                  · by_cases hl'1 : l'.1 = m
                    · have hl'_fin : l' = ⟨m, hm⟩ := Fin.ext hl'1
                      subst hl'_fin
                      have hi'_ne : i'.1 ≠ i.1 := fun h ↦ hidx (by rw [Fin.ext h])
                      rw [hvec_pos ⟨m, hm⟩ i' hi']
                      simp [neuronScalingParam, p, l₁, hi'_ne.symm]
                    · rw [hvec_pos l' i' hi']
                      simp [neuronScalingParam, p, l₁, Ne.symm hl'0, Ne.symm hl'1]
                · by_cases hl'0 : l'.1 = m + 1
                  · have hm1 : m + 1 < L - 1 := by omega
                    have ha_ne : a.1 ≠ i'.1 := by
                      intro h
                      have hl'_fin : l' = ⟨m + 1, hm1⟩ := Fin.ext hl'0
                      subst hl'_fin
                      have ha_eq : a = i' := Fin.ext h
                      exact hi' (ha_eq ▸ ha_act)
                    rw [hvec_neg l' i' hi']
                    simp [p, l₁, hl'0, ha_ne]
                  · rw [hvec_neg l' i' hi']
                    simp [p, l₁, Ne.symm hl'0]
            · intro hmem_idx
              exact absurd (Finset.mem_univ _) hmem_idx
          rw [hsingle, mul_neg, neg_eq_zero, mul_eq_zero] at hp_sum
          exact hp_sum.resolve_right hwa_ne
      have hc_inr_pos : ∀ (l : Fin (L - 1)) (hl0 : 0 < l.1)
          (i : Fin (M ⟨l.1 + 1, succ_lt_add_one l⟩)), c (Sum.inr ⟨l, i⟩) = 0 := by
        intro l hl0 i
        by_cases hi : i ∈ activeOutputUnits N (l.1 + 1) (succ_lt_add_one l)
        · exact hβ_act ((L - 1) - l.1) l.1 l.2 rfl i hi
        · let lk : Fin L := ⟨l.1, by omega⟩
          let j0 : Fin (M lk.castSucc) := ⟨0, hM lk.castSucc⟩
          let p : ParamIdx L M := ⟨lk, (⟨i.1, i.2⟩, j0)⟩
          have hp_sum := congr_fun hvec p
          rw [Finset.sum_apply, Pi.zero_apply] at hp_sum
          simp only [Pi.smul_apply, smul_eq_mul] at hp_sum
          have hsingle : (∑ idx : Idx, c idx * vec idx p) = c (Sum.inr ⟨l, i⟩) := by
            rw [Finset.sum_eq_single (Sum.inr ⟨l, i⟩)]
            · have hl_ne0 : l.1 ≠ 0 := Nat.ne_of_gt hl0
              rw [hvec_neg l i hi]
              simp [p, lk, j0, hl_ne0]
            · rintro (⟨i', k'⟩ | ⟨l', i'⟩) _ hidx
              · have hne0 : lk.1 ≠ 0 := Nat.ne_of_gt hl0
                simp [vec, p, hne0]
              · by_cases hi' : i' ∈ activeOutputUnits N (l'.1 + 1) (succ_lt_add_one l')
                · rw [hβ_act ((L - 1) - l'.1) l'.1 l'.2 rfl i' hi', zero_mul]
                · by_cases hlk' : l'.1 = l.1
                  · have hl'_eq : l' = l := Fin.ext hlk'
                    subst hl'_eq
                    have hi'_ne : i'.1 ≠ i.1 := fun h ↦ hidx (by rw [Fin.ext h])
                    rw [hvec_neg l' i' hi']
                    simp [p, lk, hi'_ne.symm]
                  · rw [hvec_neg l' i' hi']
                    simp [p, lk, Ne.symm hlk']
            · intro hmem_idx
              exact absurd (Finset.mem_univ _) hmem_idx
          rwa [hsingle] at hp_sum
      have hc_layer0 : ∀ i : Fin (M ⟨1, Nat.succ_lt_succ hL⟩),
          (∀ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) = 0) ∧
          (∀ (h1L : 0 < L - 1),
            c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) = 0) := by
        intro i
        have hrow : (∑ k : Fin (M 0 - Module.finrank ℝ U),
            c (Sum.inl (i, k)) • uOrth k) +
            (if h1L : 0 < L - 1 then
              if (Fin.cast rfl i : Fin (M ⟨0 + 1, Nat.succ_lt_succ hL⟩)) ∈
                  activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL) then 0
              else c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) • uStar
            else 0) = 0 := by
          ext j
          let p : ParamIdx L M := ⟨l0, (⟨i.1, i.2⟩, j)⟩
          have hp_sum := congr_fun hvec p
          rw [Finset.sum_apply, Pi.zero_apply] at hp_sum
          simp only [Pi.smul_apply, smul_eq_mul] at hp_sum
          have hsum_eq : (∑ idx : Idx, c idx * vec idx p) =
              (∑ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) * uOrth k j) +
              (if h1L : 0 < L - 1 then
                if (Fin.cast rfl i : Fin (M ⟨0 + 1, Nat.succ_lt_succ hL⟩)) ∈
                    activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL) then 0
                else c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) * uStar j
              else 0) := by
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
            congr 1
            · rw [Finset.sum_eq_single i]
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp [vec, p, l0]
              · intro i' _ hi'
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                have hi'_ne : i'.1 ≠ i.1 := fun h ↦ hi' (Fin.ext h)
                simp [vec, p, l0, hi'_ne.symm]
              · intro hi_mem
                exact absurd (Finset.mem_univ i) hi_mem
            · rcases Nat.eq_zero_or_pos (L - 1) with hL1 | hL1
              · simp [hL1]
              · rw [dite_eq_left hL1, Fintype.sum_sigma,
                  Finset.sum_eq_single ⟨0, hL1⟩]
                · by_cases hi_act : (Fin.cast rfl i : Fin (M ⟨0 + 1, Nat.succ_lt_succ hL⟩)) ∈
                      activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL)
                  · rw [ite_eq_left hi_act,
                      Finset.sum_eq_single (Fin.cast rfl i)]
                    · rw [hβ_act ((L - 1) - 0) 0 hL1 rfl (Fin.cast rfl i) hi_act, zero_mul]
                    · intro i' _ hi'
                      by_cases hi'_act : i' ∈ activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL)
                      · rw [hβ_act ((L - 1) - 0) 0 hL1 rfl i' hi'_act, zero_mul]
                      · have hi'_ne : i'.1 ≠ i.1 := fun h ↦ hi' (Fin.ext h)
                        rw [hvec_neg ⟨0, hL1⟩ i' hi'_act]
                        simp [p, l0, hi'_ne.symm]
                    · intro hi_mem
                      exact absurd (Finset.mem_univ _) hi_mem
                  · rw [ite_eq_right hi_act,
                      Finset.sum_eq_single (Fin.cast rfl i)]
                    · rw [hvec_neg ⟨0, hL1⟩ (Fin.cast rfl i) hi_act]
                      simp [p, l0]
                    · intro i' _ hi'
                      by_cases hi'_act : i' ∈ activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL)
                      · rw [hβ_act ((L - 1) - 0) 0 hL1 rfl i' hi'_act, zero_mul]
                      · have hi'_ne : i'.1 ≠ i.1 := fun h ↦ hi' (Fin.ext h)
                        rw [hvec_neg ⟨0, hL1⟩ i' hi'_act]
                        simp [p, l0, hi'_ne.symm]
                    · intro hi_mem
                      exact absurd (Finset.mem_univ _) hi_mem
                · intro l' _ hl'
                  have hl'_pos : 0 < l'.1 := Nat.pos_of_ne_zero (fun h ↦ hl' (Fin.ext h))
                  exact Finset.sum_eq_zero fun i' _ ↦ by
                    rw [hc_inr_pos l' hl'_pos i', zero_mul]
                · intro hl0_mem
                  exact absurd (Finset.mem_univ _) hl0_mem
          have hj_eq := hsum_eq.symm.trans hp_sum
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [← hj_eq]
          congr 1
          split_ifs <;> simp
        have h_orth_mem : (∑ k : Fin (M 0 - Module.finrank ℝ U),
            c (Sum.inl (i, k)) • uOrth k) ∈ LinearMap.ker T :=
          Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (huOrth_mem k)
        have h_uStar_zero : (if h1L : 0 < L - 1 then
            if (Fin.cast rfl i : Fin (M ⟨0 + 1, Nat.succ_lt_succ hL⟩)) ∈
                activeOutputUnits N (0 + 1) (Nat.succ_lt_succ hL) then 0
            else c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) • uStar
          else 0) = 0 := by
          split_ifs with h1L hi_act
          · rfl
          · by_contra hne0
            have hc0 : c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) ≠ 0 :=
              fun h ↦ hne0 (by rw [h, zero_smul])
            have huStar_eq : uStar = -(c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩))⁻¹ •
                (∑ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) • uOrth k) := by
              have hrow' := hrow
              rw [dite_eq_left h1L, ite_eq_right hi_act] at hrow'
              have hadd : c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) • uStar =
                  -(∑ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) • uOrth k) :=
                eq_neg_of_add_eq_zero_right hrow'
              calc uStar = (c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩))⁻¹ •
                      (c (Sum.inr ⟨⟨0, h1L⟩, Fin.cast rfl i⟩) • uStar) := by
                    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
                _ = _ := by rw [hadd, smul_neg, neg_smul]
            exact huStar_not_mem (huStar_eq ▸ Submodule.smul_mem _ _ h_orth_mem)
          · rfl
        rw [h_uStar_zero, add_zero] at hrow
        have hk_zero : ∀ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) = 0 := by
          let d : Fin (Module.finrank ℝ (LinearMap.ker T)) → ℝ := fun m ↦
            if hm : m.1 < M 0 - Module.finrank ℝ U then c (Sum.inl (i, ⟨m.1, hm⟩)) else 0
          have hd_sum : ∑ m, d m • (bOrth m : Fin (M 0) → ℝ) = 0 := by
            have hsum_orth : (∑ m : Fin (Module.finrank ℝ (LinearMap.ker T)),
                d m • (bOrth m : Fin (M 0) → ℝ)) =
                ∑ k : Fin (M 0 - Module.finrank ℝ U), c (Sum.inl (i, k)) • uOrth k := by
              rw [← Finset.sum_subset
                (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hdim_kerT)))]
              · rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                change d ⟨k.1, lt_of_lt_of_le k.2 hdim_kerT⟩ •
                    (bOrth ⟨k.1, lt_of_lt_of_le k.2 hdim_kerT⟩ : Fin (M 0) → ℝ) =
                  c (Sum.inl (i, k)) • uOrth k
                dsimp only [d]
                rw [dite_eq_left k.2]
              · intro m _ hm
                have hm' : ¬ m.1 < M 0 - Module.finrank ℝ U := fun hlt ↦
                  hm (Finset.mem_map.mpr ⟨⟨m.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [d, hm']
            exact hsum_orth.trans hrow
          have hd_li := Fintype.linearIndependent_iff.mp bOrth.linearIndependent d
            (Subtype.ext (by simpa using hd_sum))
          intro k
          have hk' := hd_li ⟨k.1, lt_of_lt_of_le k.2 hdim_kerT⟩
          simpa [d, k.2] using hk'
        refine ⟨hk_zero, fun h1L ↦ ?_⟩
        rw [dite_eq_left h1L] at h_uStar_zero
        split_ifs at h_uStar_zero with hi_act
        · exact hβ_act ((L - 1) - 0) 0 h1L rfl _ hi_act
        · rcases smul_eq_zero.mp h_uStar_zero with hc | hu
          · exact hc
          · exact absurd (hu ▸ (LinearMap.ker T).zero_mem) huStar_not_mem
      rintro (⟨i, k⟩ | ⟨⟨l, hl⟩, i⟩)
      · exact (hc_layer0 i).1 k
      · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
        · exact (hc_layer0 (Fin.cast rfl i)).2 hl
        · exact hc_inr_pos ⟨l, hl⟩ hl_pos i
    calc M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - Module.finrank ℝ U) + totalHiddenNeurons L M
        = Fintype.card Idx := hcard.symm
      _ ≤ Module.finrank ℝ (kerSubspaceOn N U) := hli.fintype_card_le_finrank

namespace NonlinearDNN

/-- **Multi-layer empirical outer-product Hessian rank bound (Fact 11, empirical form)**:
for any $1 \le L$ and any $1$-homogeneous activations $\sigma_l(z) = \sigma'_l(z) z$,
$$\mathrm{rank}(H_o^S) \le p - M_1 (M_0 - \mathrm{rank}(X)) - \sum_{i=1}^{L-1} M_i.$$ -/
theorem rank_empiricalOuterHessian_le {L S : ℕ} (hL : 1 ≤ L) {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M)
    (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    (N.empiricalOuterHessian X).rank ≤
      totalParams L M - M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - X.rank) -
        totalHiddenNeurons L M := by
  by_cases hM_zero : ∃ j : Fin (L + 1), M j = 0
  · obtain ⟨j₀, hj₀⟩ := hM_zero
    have hJ0 : N.datasetJacobian X = 0 := by
      ext ⟨s, c⟩ p
      exact congr_fun (congr_fun (nonlinearFullJacobian_eq_zero_of_width_zero N hact hj₀ _) c) p
    have hH0 : N.empiricalOuterHessian X = 0 := by
      rw [empiricalOuterHessian_eq_datasetJacobian, hJ0, Matrix.transpose_zero, Matrix.zero_mul,
        smul_zero]
    rw [hH0, Matrix.rank_zero]
    exact Nat.zero_le _
  · push Not at hM_zero
    have hM : ∀ j : Fin (L + 1), 0 < M j := fun j ↦ Nat.pos_of_ne_zero (hM_zero j)
    let U := LinearMap.range X.mulVecLin
    have hker : kerSubspaceOn N U ≤ LinearMap.ker (N.datasetJacobian X).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨s, c⟩
      have hxs : (fun j ↦ X j s) ∈ U := ⟨Pi.single s 1, by
        ext j; simp [Matrix.mulVec_single]⟩
      have hvs := congr_fun (hv (fun j ↦ X j s) hxs) c
      simpa [Matrix.mulVec, dotProduct, datasetJacobian_apply,
        nonlinearFullJacobian_apply] using hvs
    have hdim_ker : M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - X.rank) + totalHiddenNeurons L M ≤
        Module.finrank ℝ (LinearMap.ker (N.datasetJacobian X).mulVecLin) :=
      (finrank_kerSubspaceOn_ge hL hM N hact U).trans (Submodule.finrank_mono hker)
    have hnull := (N.datasetJacobian X).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, card_paramIdx] at hnull
    have hrk_le : (N.empiricalOuterHessian X).rank ≤ (N.datasetJacobian X).rank := by
      rw [empiricalOuterHessian_eq_datasetJacobian]
      have hsmul : ((1 / (S : ℝ)) • ((N.datasetJacobian X)ᵀ * N.datasetJacobian X)).rank ≤
          ((N.datasetJacobian X)ᵀ * N.datasetJacobian X).rank := by
        rw [Matrix.rank, Matrix.rank]
        refine Submodule.finrank_mono ?_
        rintro y ⟨v, rfl⟩
        refine ⟨(1 / (S : ℝ)) • v, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul]
      exact hsmul.trans (Matrix.rank_mul_le_right (N.datasetJacobian X)ᵀ (N.datasetJacobian X))
    omega

/-- **Multi-layer population flat-direction nullspace lower bound (Fact 11, nullspace form)**:
for any $1 \le L$ with positive layer widths and $1$-homogeneous activations, the kernel of
`N.populationOuterHessian μ` has dimension at least $M_1(M_0 - r) + \sum_{i=1}^{L-1} M_i$
where $r = \mathrm{rank}(\Sigma_{xx})$. -/
theorem finrank_ker_populationOuterHessian_ge {L : ℕ} (hL : 1 ≤ L) {M : Fin (L + 1) → ℕ}
    (hM : ∀ j : Fin (L + 1), 0 < M j) (N : NonlinearDNN L M)
    (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    (μ : Measure (Fin (M 0) → ℝ))
    (hSxx : ∀ i j : Fin (M 0), Integrable (fun x : Fin (M 0) → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hInt : ∀ p q, Integrable (fun x : Fin (M 0) → ℝ ↦
      ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q) μ) :
    M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - (populationInputCov μ).rank) + totalHiddenNeurons L M ≤
      Module.finrank ℝ (LinearMap.ker (N.populationOuterHessian μ).mulVecLin) := by
  let U := LinearMap.range (populationInputCov μ).mulVecLin
  have hae_U : ∀ᵐ x ∂μ, x ∈ U := ae_mem_range_populationInputCov hSxx
  have hker : kerSubspaceOn N U ≤ LinearMap.ker (N.populationOuterHessian μ).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext p
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    let A : (Fin (M 0) → ℝ) → ParamIdx L M → ParamIdx L M → ℝ :=
      fun x p q ↦ ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q
    have hIntA : Integrable A μ := Integrable.of_eval fun a ↦ Integrable.of_eval (hInt a)
    let L_row : (ParamIdx L M → ParamIdx L M → ℝ) →L[ℝ] ℝ :=
      ({ toFun := fun B ↦ ∑ q : ParamIdx L M, B p q * v q
         map_add' := fun B₁ B₂ ↦ by simp [Finset.sum_add_distrib, add_mul]
         map_smul' := fun c B ↦ by simp [Finset.mul_sum, mul_assoc] } :
        (ParamIdx L M → ParamIdx L M → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hlin : (∑ q : ParamIdx L M, N.populationOuterHessian μ p q * v q) =
        ∫ x, (∑ q : ParamIdx L M,
          ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q * v q) ∂μ := by
      rw [N.populationOuterHessian_def, matrix_integral_eq_of_pi']
      exact (L_row.integral_comp_comm hIntA).symm
    have hae_zero : (fun x : Fin (M 0) → ℝ ↦
        ∑ q : ParamIdx L M,
          ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q * v q) =ᵐ[μ] 0 :=
      hae_U.mono fun x hx ↦ by
        have hvx : N.nonlinearFullJacobian x *ᵥ v = 0 := hv x hx
        have hmul : ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) *ᵥ v = 0 := by
          rw [← Matrix.mulVec_mulVec, hvx, Matrix.mulVec_zero]
        simpa [Matrix.mulVec, dotProduct] using congr_fun hmul p
    rw [hlin, integral_congr_ae hae_zero]
    simp
  exact (finrank_kerSubspaceOn_ge hL hM N hact U).trans (Submodule.finrank_mono hker)

/-- **Multi-layer population outer-product Hessian rank bound (Fact 11, population form)**:
for any $1 \le L$ and any $1$-homogeneous activations $\sigma_l(z) = \sigma'_l(z) z$,
$$\mathrm{rank}(H_o) \le p - M_1 (M_0 - \mathrm{rank}(\Sigma_{xx})) - \sum_{i=1}^{L-1} M_i.$$ -/
theorem rank_populationOuterHessian_le {L : ℕ} (hL : 1 ≤ L) {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M)
    (hact : ∀ l : Fin L, IsHomogeneousActivation (N.act l) (N.actDeriv l))
    (μ : Measure (Fin (M 0) → ℝ))
    (hSxx : ∀ i j : Fin (M 0), Integrable (fun x : Fin (M 0) → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hInt : ∀ p q, Integrable (fun x : Fin (M 0) → ℝ ↦
      ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q) μ) :
    (N.populationOuterHessian μ).rank ≤
      totalParams L M - M ⟨1, Nat.succ_lt_succ hL⟩ * (M 0 - (populationInputCov μ).rank) -
        totalHiddenNeurons L M := by
  by_cases hM_zero : ∃ j : Fin (L + 1), M j = 0
  · obtain ⟨j₀, hj₀⟩ := hM_zero
    have hH0 : N.populationOuterHessian μ = 0 := by
      rw [populationOuterHessian_def, matrix_integral_eq_of_pi']
      have h0 : (fun x : Fin (M 0) → ℝ ↦ fun p q : ParamIdx L M ↦
          ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q) = 0 := by
        ext x p q
        rw [nonlinearFullJacobian_eq_zero_of_width_zero N hact hj₀ x, Matrix.transpose_zero,
          Matrix.zero_mul]
        rfl
      rw [h0]
      simp
    rw [hH0, Matrix.rank_zero]
    exact Nat.zero_le _
  · push Not at hM_zero
    have hM : ∀ j : Fin (L + 1), 0 < M j := fun j ↦ Nat.pos_of_ne_zero (hM_zero j)
    have hdim_ker := finrank_ker_populationOuterHessian_ge hL hM N hact μ hSxx hInt
    have hnull := (N.populationOuterHessian μ).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, card_paramIdx] at hnull
    omega

end NonlinearDNN

/-- **Multi-layer ReLU joint satisfiability witness (Fact 11)**: on a $3$-layer ReLU network
$M = (3, 2, 2, 2)$ ($p = 14$, $M_1 = 2$, $M_1 + M_2 = 4$) and rank-deficient dataset
$X \in \mathbb{R}^{3 \times 2}$ of rank $r = 2 < 3 = d$, `rank_empiricalOuterHessian_le` gives
$\mathrm{rank}(H_o) \le 14 - 2(3 - 2) - 4 = 8 < 14$ with $0 < \mathrm{rank}(H_o)$. -/
theorem exists_joint_multiLayer_relu_hessian_witness :
    ∃ (N : NonlinearDNN 3 ![3, 2, 2, 2]) (X : Matrix (Fin 3) (Fin 2) ℝ),
      (∀ l : Fin 3, IsHomogeneousActivation (N.act l) (N.actDeriv l)) ∧
      X.rank = 2 ∧
      0 < (N.empiricalOuterHessian X).rank ∧
      (N.empiricalOuterHessian X).rank ≤ 8 ∧
      totalParams 3 ![3, 2, 2, 2] -
        (![3, 2, 2, 2] : Fin 4 → ℕ) 1 * (3 - X.rank) -
        totalHiddenNeurons 3 ![3, 2, 2, 2] = 8 := by
  let W0 : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let W1 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : NonlinearDNN 3 ![3, 2, 2, 2] :=
    { weights := fun l ↦ match l with | ⟨0, _⟩ => W0 | ⟨1, _⟩ => W1 | ⟨2, _⟩ => W2
      act := fun _ ↦ relu
      actDeriv := fun _ ↦ reluDeriv }
  let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let Lmat : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  have hLX : Lmat * X = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Lmat, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hrkX : X.rank = 2 := by
    refine le_antisymm (X.rank_le_card_width.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_right Lmat X
    rwa [hLX, Matrix.rank_one, Fintype.card_fin] at h
  have hact : ∀ l : Fin 3, IsHomogeneousActivation (N.act l) (N.actDeriv l) :=
    fun _ ↦ isHomogeneousActivation_relu
  have hbound : (N.empiricalOuterHessian X).rank ≤ 8 := by
    have h := N.rank_empiricalOuterHessian_le (by decide : 1 ≤ 3) hact X
    have hp : totalParams 3 ![3, 2, 2, 2] = 14 := by
      simp [totalParams_def, Fin.sum_univ_three]
    have hh : totalHiddenNeurons 3 ![3, 2, 2, 2] = 4 := by
      simp [totalHiddenNeurons_def, Fin.sum_univ_two]
    simpa [hrkX, hp, hh] using h
  have hpos : 0 < (N.empiricalOuterHessian X).rank := by
    by_contra h0
    have hrk0 : (N.empiricalOuterHessian X).rank = 0 := Nat.eq_zero_of_not_pos h0
    let l2 : Fin 3 := 2
    let p : ParamIdx 3 ![3, 2, 2, 2] := ⟨l2, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
    let X' : Matrix (Fin (![3, 2, 2, 2] 0)) (Fin 2) ℝ := X
    have hmul0 : N.empiricalOuterHessian X' *ᵥ Pi.single p 1 = 0 := by
      rw [← Submodule.mem_bot ℝ, ← Submodule.finrank_eq_zero.mp hrk0]
      exact ⟨Pi.single p 1, rfl⟩
    have hp0 : N.empiricalOuterHessian X' p p = 0 := by
      simpa [Matrix.mulVec_single] using congr_fun hmul0 p
    have hp0' : (1 / (2 : ℝ)) *
        ((N.nonlinearFullJacobian (fun j ↦ X' j 0) ⟨0, by decide⟩ p ^ 2 +
          N.nonlinearFullJacobian (fun j ↦ X' j 0) ⟨1, by decide⟩ p ^ 2) +
         (N.nonlinearFullJacobian (fun j ↦ X' j 1) ⟨0, by decide⟩ p ^ 2 +
          N.nonlinearFullJacobian (fun j ↦ X' j 1) ⟨1, by decide⟩ p ^ 2)) = 0 := by
      rw [NonlinearDNN.empiricalOuterHessian_def] at hp0
      have hsum_out : ∀ f : Fin (![3, 2, 2, 2] (Fin.last 3)) → ℝ,
          ∑ c, f c = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦ Fin.sum_univ_two f
      simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at hp0
      rw [hsum_out, hsum_out] at hp0
      simpa [sq] using hp0
    have hsuf_eq : ∀ (x' : Fin (![3, 2, 2, 2] 0) → ℝ)
        (c₁ : Fin (![3, 2, 2, 2] (Fin.last 3)))
        (c₂ : Fin (![3, 2, 2, 2] (2 : Fin 3).succ)),
        (N.jacobianLinearNet x').suffixChain 2 c₁ c₂ = if c₁.1 = c₂.1 then 1 else 0 := by
      intro x' c₁ c₂
      have h1 := congr_fun (congr_fun
        ((N.jacobianLinearNet x').weightChainFwd_self (Fin.last 3) le_rfl) c₁) ⟨c₂.1, c₂.2⟩
      change (N.jacobianLinearNet x').suffixChain 2 c₁ c₂ = _ at h1
      rw [h1, Matrix.one_apply]
      by_cases hc : c₁ = ⟨c₂.1, c₂.2⟩
      · have hc1 : c₁.1 = c₂.1 := congrArg Fin.val hc
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h)]
      · have hc1 : c₁.1 ≠ c₂.1 := fun h ↦ hc (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)]
    have hsum_mid : ∀ f : Fin (![3, 2, 2, 2] (2 : Fin 3).succ) → ℝ,
        ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦ Fin.sum_univ_two f
    have hsum0 : ∀ f : Fin (![3, 2, 2, 2] (0 : Fin 3).castSucc) → ℝ,
        ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
      fun f ↦ Fin.sum_univ_three f
    have hsum1 : ∀ f : Fin (![3, 2, 2, 2] (1 : Fin 3).castSucc) → ℝ,
        ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦ Fin.sum_univ_two f
    have hsum2 : ∀ f : Fin (![3, 2, 2, 2] (2 : Fin 3).castSucc) → ℝ,
        ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦ Fin.sum_univ_two f
    have h00 : N.nonlinearFullJacobian (fun j ↦ X' j 0) ⟨0, by decide⟩ p = 1 := by
      simp only [p, l2, NonlinearDNN.nonlinearFullJacobian_apply,
        NonlinearDNN.nonlinearLayerJacobian_apply, Matrix.mul_apply, hsuf_eq, hsum_mid]
      have hf1 : N.forwardAct 1 (fun j ↦ X' j 0) =
          fun i : Fin (![3, 2, 2, 2] 1) ↦ if i.1 = 0 then 1 else 0 := by
        ext i
        rw [show N.forwardAct 1 (fun j ↦ X' j 0) i =
            N.layerMap 0 (fun j ↦ X' j 0) i from rfl,
          NonlinearDNN.layerMap_apply, Matrix.mulVec, dotProduct, hsum0]
        fin_cases i <;> simp [N, W0, X', X, relu_def]
      have hf2 : N.forwardAct (2 : Fin 3).castSucc (fun j ↦ X' j 0) =
          fun i : Fin (![3, 2, 2, 2] (2 : Fin 3).castSucc) ↦ if i.1 = 0 then 1 else 0 := by
        ext i
        rw [show N.forwardAct (2 : Fin 3).castSucc (fun j ↦ X' j 0) i =
            N.layerMap 1 (N.forwardAct 1 (fun j ↦ X' j 0)) i from rfl,
          NonlinearDNN.layerMap_apply, hf1, Matrix.mulVec, dotProduct, hsum1]
        fin_cases i <;> simp [N, W1, relu_def]
      rw [NonlinearDNN.actDerivDiag_apply, NonlinearDNN.actDerivDiag_apply, hf2,
        Matrix.mulVec, dotProduct, hsum2]
      simp [N, W2, reluDeriv_def]
    have h01 : N.nonlinearFullJacobian (fun j ↦ X' j 0) ⟨1, by decide⟩ p = 0 := by
      simp only [p, l2, NonlinearDNN.nonlinearFullJacobian_apply,
        NonlinearDNN.nonlinearLayerJacobian_apply, Matrix.mul_apply, hsuf_eq, hsum_mid,
        NonlinearDNN.actDerivDiag_apply]
      simp
    have h10 : N.nonlinearFullJacobian (fun j ↦ X' j 1) ⟨0, by decide⟩ p = 0 := by
      simp only [p, l2, NonlinearDNN.nonlinearFullJacobian_apply,
        NonlinearDNN.nonlinearLayerJacobian_apply, Matrix.mul_apply, hsuf_eq, hsum_mid]
      have hf1 : N.forwardAct 1 (fun j ↦ X' j 1) =
          fun i : Fin (![3, 2, 2, 2] 1) ↦ if i.1 = 1 then 1 else 0 := by
        ext i
        rw [show N.forwardAct 1 (fun j ↦ X' j 1) i =
            N.layerMap 0 (fun j ↦ X' j 1) i from rfl,
          NonlinearDNN.layerMap_apply, Matrix.mulVec, dotProduct, hsum0]
        fin_cases i <;> simp [N, W0, X', X, relu_def]
      have hf2 : N.forwardAct (2 : Fin 3).castSucc (fun j ↦ X' j 1) =
          fun i : Fin (![3, 2, 2, 2] (2 : Fin 3).castSucc) ↦ if i.1 = 1 then 1 else 0 := by
        ext i
        rw [show N.forwardAct (2 : Fin 3).castSucc (fun j ↦ X' j 1) i =
            N.layerMap 1 (N.forwardAct 1 (fun j ↦ X' j 1)) i from rfl,
          NonlinearDNN.layerMap_apply, hf1, Matrix.mulVec, dotProduct, hsum1]
        fin_cases i <;> simp [N, W1, relu_def]
      rw [hf2]
      simp
    have h11 : N.nonlinearFullJacobian (fun j ↦ X' j 1) ⟨1, by decide⟩ p = 0 := by
      simp only [p, l2, NonlinearDNN.nonlinearFullJacobian_apply,
        NonlinearDNN.nonlinearLayerJacobian_apply, Matrix.mul_apply, hsuf_eq, hsum_mid,
        NonlinearDNN.actDerivDiag_apply]
      simp
    rw [h00, h01, h10, h11] at hp0'
    norm_num at hp0'
  have hformula : totalParams 3 ![3, 2, 2, 2] -
      (![3, 2, 2, 2] : Fin 4 → ℕ) 1 * (3 - X.rank) -
      totalHiddenNeurons 3 ![3, 2, 2, 2] = 8 := by
    have hp : totalParams 3 ![3, 2, 2, 2] = 14 := by
      simp [totalParams_def, Fin.sum_univ_three]
    have hh : totalHiddenNeurons 3 ![3, 2, 2, 2] = 4 := by
      simp [totalHiddenNeurons_def, Fin.sum_univ_two]
    rw [hrkX, hp, hh]
    rfl
  exact ⟨N, X, hact, hrkX, hpos, hbound, hformula⟩

end Papers.arxiv_2106_16225
