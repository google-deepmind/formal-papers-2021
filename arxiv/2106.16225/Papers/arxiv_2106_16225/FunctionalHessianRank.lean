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

public import Papers.arxiv_2106_16225.HessianStructure
public import Papers.arxiv_2106_16225.Tools

/-!
# Rank of the Functional Hessian and Overall Loss Hessian Bounds

This module formalizes the column-block and full rank formulas and upper bounds for the functional
Hessian $H_f$, the exact $2$-layer functional Hessian rank, the residual-weight alignment sharpness
witness at depth $L = 3$, and the overall loss Hessian $H_{\mathcal{L}} = H_o + H_f$ rank bound,
empirical rank gap, and network rank-deficiency identity from Sections 4.3–4.4 and Appendix S4 of
S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into Structure and Rank of Neural
Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16225.minFuncDim`, `Papers.arxiv_2106_16225.funcColTargetRank`,
  `Papers.arxiv_2106_16225.minFuncDim_eq_rank_or_exists_bottleneck`: functional effective minimum
  dimension $q = \min(M_0, \dots, M_L, s)$ and target column-block rank formula.
* `Papers.arxiv_2106_16225.DeepLinearNet.functionalHessian_eq_zero_of_one`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_transFunctionalHessianColBlock_two_zero`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_transFunctionalHessianColBlock_two_one`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_functionalHessian_two`: $L = 1$ vanishing and exact
  $L = 2$ column-block and full functional Hessian rank.
* `Papers.arxiv_2106_16225.DeepLinearNet.rank_transFunctionalHessianColBlock_le`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_functionalHessian_le`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_transFunctionalHessianColBlock_eq_of_nonbottleneck`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_transFunctionalHessianColBlock_eq_of_bottleneck`,
  `Papers.arxiv_2106_16225.exists_counterexample_funcColRank_alignment`: unconditional bounds,
  exact column-block rank equalities, and the $L = 3$ alignment counterexample.
* `Papers.arxiv_2106_16225.DeepLinearNet.rank_lossHessian_le`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_lossHessian_le_of_le_rank`,
  `Papers.arxiv_2106_16225.empiricalLossHessianRank`,
  `Papers.arxiv_2106_16225.lossHessianUpperBound_sub_empiricalLossHessianRank`,
  `Papers.arxiv_2106_16225.totalParams_sub_empiricalLossHessianRank`: overall loss Hessian bounds,
  additive gap $2qs - q^2$, and parameter rank-deficiency identity.

## Source correspondence

* Section 4.3 (`main.tex:291-331`, Theorem 5 `\label{theorem:func-hess-cols}`, Corollary 6
  `\label{corollary:functional-rank}`) & Appendix S4 (`supplementary.tex:702-1043`).
* Section 4.4 (`main.tex:333-349`, Fact 7 `\label{eq:rank-formula}`).
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix
open scoped Kronecker

/-! ### 1. Functional minimum dimension, $L = 1$ vanishing, and exact $L = 2$ rank -/

/-- Functional effective minimum dimension $q = \min(M_0, M_1, \dots, M_L, s)$. -/
def minFuncDim (L : ℕ) (M : Fin (L + 1) → ℕ) (s : ℕ) : ℕ :=
  min (Finset.univ.inf' Finset.univ_nonempty M) s

/-- Definitional expansion of `minFuncDim`. -/
theorem minFuncDim_def (L : ℕ) (M : Fin (L + 1) → ℕ) (s : ℕ) :
    minFuncDim L M s = min (Finset.univ.inf' Finset.univ_nonempty M) s := by rfl

/-- `minFuncDim L M s` is bounded above by every layer width `M i`. -/
theorem minFuncDim_le_layer {L : ℕ} {M : Fin (L + 1) → ℕ} {s : ℕ} (i : Fin (L + 1)) :
    minFuncDim L M s ≤ M i :=
  (min_le_left _ _).trans (Finset.inf'_le M (Finset.mem_univ i))

/-- `minFuncDim L M s` is bounded above by `s`. -/
theorem minFuncDim_le_s (L : ℕ) (M : Fin (L + 1) → ℕ) (s : ℕ) : minFuncDim L M s ≤ s :=
  min_le_right _ _

/-- **Non-bottleneck vs. hidden-bottleneck dichotomy for `minFuncDim`**. Since
$\mathrm{rank}(\Omega) \le \min(M_L, M_0)$, either $q = \mathrm{rank}(\Omega)$ or
$q = M_m < \mathrm{rank}(\Omega)$ at a strictly interior hidden layer $0 < m < L$. -/
theorem minFuncDim_eq_rank_or_exists_bottleneck {L : ℕ} {M : Fin (L + 1) → ℕ}
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    minFuncDim L M Ω.rank = Ω.rank ∨
      ∃ m : Fin (L + 1), 0 < m.1 ∧ m.1 < L ∧ M m = minFuncDim L M Ω.rank ∧ M m < Ω.rank := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
  by_cases hle : Ω.rank ≤ M m
  · left; rw [minFuncDim_def, hm]; exact min_eq_right hle
  · right; push Not at hle
    have h0 : Ω.rank ≤ M 0 := Ω.rank_le_width
    have hlast : Ω.rank ≤ M (Fin.last L) := Ω.rank_le_height
    have hm0 : m ≠ 0 := fun h ↦ by subst h; omega
    have hne : m.1 ≠ L := fun h ↦ by have := Fin.ext (a := m) (b := Fin.last L) h; subst this; omega
    exact ⟨m, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0), by omega,
      by rw [minFuncDim_def, hm, min_eq_left hle.le], hle⟩

/-- Target rank formula for the `l`-th column block $\widehat{H}_f^{\bullet l}$ of the transposed
functional Hessian with residual covariance rank `s` and $q = \mathrm{minFuncDim}(L, M, s)$. -/
def funcColTargetRank (L : ℕ) (M : Fin (L + 1) → ℕ) (s : ℕ) (l : Fin L) : ℕ :=
  let q := minFuncDim L M s
  if l.1 = 0 then q * M l.succ + q * s - q ^ 2
  else if l.1 + 1 = L then q * M l.castSucc + q * s - q ^ 2
  else q * M l.castSucc + q * M l.succ - q ^ 2

/-- Definitional expansion of `funcColTargetRank`. -/
theorem funcColTargetRank_def (L : ℕ) (M : Fin (L + 1) → ℕ) (s : ℕ) (l : Fin L) :
    funcColTargetRank L M s l =
      let q := minFuncDim L M s
      if l.1 = 0 then q * M l.succ + q * s - q ^ 2
      else if l.1 + 1 = L then q * M l.castSucc + q * s - q ^ 2
      else q * M l.castSucc + q * M l.succ - q ^ 2 := by rfl

private lemma mul_add_mul_sub_sq_eq_mul_of_min {m s q : ℕ} (hq : q = min m s) :
    q * m + q * s - q ^ 2 = m * s := by
  rcases le_total m s with hms | hsm
  · rw [hq.trans (min_eq_left hms), show m * m + m * s = m * s + m ^ 2 by ring, Nat.add_sub_cancel]
  · rw [hq.trans (min_eq_right hsm), show s * m + s * s = m * s + s ^ 2 by ring, Nat.add_sub_cancel]

namespace DeepLinearNet

private lemma transFunctionalHessian_apply {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (p : ParamIdx L M) (q : TransParamIdx L M) :
    W.transFunctionalHessian Ω p q = W.transFunctionalHessianBlock Ω p.1 q.1 p.2 q.2 := rfl

/-- For a $1$-layer linear network ($L = 1$), the transposed functional Hessian vanishes. -/
@[simp, grind =]
theorem transFunctionalHessian_eq_zero_of_one {M : Fin 2 → ℕ} (W : DeepLinearNet 1 M)
    (Ω : Matrix (Fin (M (Fin.last 1))) (Fin (M 0)) ℝ) : W.transFunctionalHessian Ω = 0 := by
  ext ⟨k, _⟩ ⟨l, _⟩; obtain rfl := Subsingleton.elim k l; simp [transFunctionalHessian_apply]

/-- For a $1$-layer linear network ($L = 1$), the functional Hessian vanishes. -/
@[simp, grind =]
theorem functionalHessian_eq_zero_of_one {M : Fin 2 → ℕ} (W : DeepLinearNet 1 M)
    (Ω : Matrix (Fin (M (Fin.last 1))) (Fin (M 0)) ℝ) : W.functionalHessian Ω = 0 := by
  rw [functionalHessian_eq_transFunctionalHessian_mul_blockKroneckerComm,
    transFunctionalHessian_eq_zero_of_one, Matrix.zero_mul]

/-- For a $1$-layer linear network ($L = 1$), the functional Hessian has rank $0$. -/
theorem rank_functionalHessian_of_one {M : Fin 2 → ℕ} (W : DeepLinearNet 1 M)
    (Ω : Matrix (Fin (M (Fin.last 1))) (Fin (M 0)) ℝ) : (W.functionalHessian Ω).rank = 0 := by
  rw [functionalHessian_eq_zero_of_one, Matrix.rank_zero]

private lemma minFuncDim_two_eq_min {M : Fin 3 → ℕ}
    (Ω : Matrix (Fin (M (Fin.last 2))) (Fin (M 0)) ℝ) :
    minFuncDim 2 M Ω.rank = min (M 1) Ω.rank := by
  refine le_antisymm (le_min (minFuncDim_le_layer 1) (minFuncDim_le_s 2 M Ω.rank)) ?_
  rw [minFuncDim_def, le_min_iff, Finset.le_inf'_iff]
  refine ⟨fun i _ ↦ ?_, min_le_right _ _⟩
  fin_cases i
  · exact (min_le_right _ _).trans Ω.rank_le_width
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans Ω.rank_le_height

/-- **Exact column-`0` functional Hessian rank for $2$-layer networks** ($L = 2$). -/
theorem rank_transFunctionalHessianColBlock_two_zero {M : Fin 3 → ℕ} (W : DeepLinearNet 2 M)
    (Ω : Matrix (Fin (M (Fin.last 2))) (Fin (M 0)) ℝ) :
    (W.transFunctionalHessianColBlock Ω 0).rank = M 1 * Ω.rank ∧
      (W.transFunctionalHessianColBlock Ω 0).rank = funcColTargetRank 2 M Ω.rank 0 := by
  have hker : LinearMap.ker (W.transFunctionalHessianColBlock Ω 0).mulVecLin =
      LinearMap.ker (W.transFunctionalHessianBlock Ω 1 0).mulVecLin := by
    change LinearMap.ker (blockRows (W.transFunctionalHessianBlock Ω · 0)).mulVecLin = _
    rw [ker_blockRows_mulVecLin]; ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two]
  have hblk : W.transFunctionalHessianBlock Ω 1 0 =
      Ω ⊗ₖ (1 : Matrix (Fin (M 1)) (Fin (M 1)) ℝ) := by
    rw [transFunctionalHessianBlock_of_gt W Ω (by decide : (0 : Fin 2) < 1)]
    change (W.weightChainBwd (Fin.last 2) (Fin.last 2) le_rfl * Ω *
      W.weightChainBwd 0 0 le_rfl) ⊗ₖ W.weightChainFwd 1 1 le_rfl = _
    rw [W.weightChainBwd_self, W.weightChainBwd_self, W.weightChainFwd_self,
      Matrix.one_mul, Matrix.mul_one]
  have hrk : (W.transFunctionalHessianColBlock Ω 0).rank = M 1 * Ω.rank := by
    rw [rank_eq_of_ker_mulVecLin_eq hker, hblk, Matrix.rank_kronecker, Matrix.rank_one,
      Fintype.card_fin, Nat.mul_comm]
  exact ⟨hrk, hrk.trans ((mul_add_mul_sub_sq_eq_mul_of_min (minFuncDim_two_eq_min Ω)).symm)⟩

/-- **Exact column-`1` functional Hessian rank for $2$-layer networks** ($L = 2$). -/
theorem rank_transFunctionalHessianColBlock_two_one {M : Fin 3 → ℕ} (W : DeepLinearNet 2 M)
    (Ω : Matrix (Fin (M (Fin.last 2))) (Fin (M 0)) ℝ) :
    (W.transFunctionalHessianColBlock Ω 1).rank = M 1 * Ω.rank ∧
      (W.transFunctionalHessianColBlock Ω 1).rank = funcColTargetRank 2 M Ω.rank 1 := by
  have hker : LinearMap.ker (W.transFunctionalHessianColBlock Ω 1).mulVecLin =
      LinearMap.ker (W.transFunctionalHessianBlock Ω 0 1).mulVecLin := by
    change LinearMap.ker (blockRows (W.transFunctionalHessianBlock Ω · 1)).mulVecLin = _
    rw [ker_blockRows_mulVecLin]; ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two]
  have hblk : W.transFunctionalHessianBlock Ω 0 1 =
      (1 : Matrix (Fin (M 1)) (Fin (M 1)) ℝ) ⊗ₖ Ωᵀ := by
    rw [transFunctionalHessianBlock_of_lt W Ω (by decide : (0 : Fin 2) < 1)]
    change W.weightChainBwd 1 1 le_rfl ⊗ₖ
      (W.weightChainFwd 0 0 le_rfl * Ωᵀ * W.weightChainFwd (Fin.last 2) (Fin.last 2) le_rfl) = _
    rw [W.weightChainBwd_self, W.weightChainFwd_self, W.weightChainFwd_self,
      Matrix.one_mul, Matrix.mul_one]
  have hrk : (W.transFunctionalHessianColBlock Ω 1).rank = M 1 * Ω.rank := by
    rw [rank_eq_of_ker_mulVecLin_eq hker, hblk, Matrix.rank_kronecker, Matrix.rank_one,
      Fintype.card_fin, Matrix.rank_transpose]
  exact ⟨hrk, hrk.trans ((mul_add_mul_sub_sq_eq_mul_of_min (minFuncDim_two_eq_min Ω)).symm)⟩

/-- **Exact full functional Hessian rank for $2$-layer networks** ($L = 2$): column $0$ and column
$1$ are supported on disjoint row blocks, so the functional Hessian bound holds with equality. -/
theorem rank_functionalHessian_two {M : Fin 3 → ℕ} (W : DeepLinearNet 2 M)
    (Ω : Matrix (Fin (M (Fin.last 2))) (Fin (M 0)) ℝ) :
    (W.functionalHessian Ω).rank = 2 * M 1 * Ω.rank ∧
      (W.functionalHessian Ω).rank =
        2 * minFuncDim 2 M Ω.rank * totalHiddenNeurons 2 M +
          2 * minFuncDim 2 M Ω.rank * Ω.rank - 2 * minFuncDim 2 M Ω.rank ^ 2 := by
  let A := W.transFunctionalHessianBlock Ω 0 1
  let B := W.transFunctionalHessianBlock Ω 1 0
  let e : (TransParamIdx 2 M → ℝ) ≃ₗ[ℝ]
      (Fin (M (1 : Fin 2).castSucc) × Fin (M (1 : Fin 2).succ) → ℝ) ×
        (Fin (M (0 : Fin 2).castSucc) × Fin (M (0 : Fin 2).succ) → ℝ) :=
    { toFun := fun x ↦ (fun pq ↦ x ⟨1, pq⟩, fun pq ↦ x ⟨0, pq⟩)
      invFun := fun uv ⟨l, pq⟩ ↦ match l with | ⟨0, _⟩ => uv.2 pq | ⟨1, _⟩ => uv.1 pq
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext ⟨l, _⟩; fin_cases l <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hker_iff : ∀ x, x ∈ LinearMap.ker (W.transFunctionalHessian Ω).mulVecLin ↔
      (e x).1 ∈ LinearMap.ker A.mulVecLin ∧ (e x).2 ∈ LinearMap.ker B.mulVecLin := fun x ↦ by
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hx ↦ ⟨funext fun ij ↦ ?_, funext fun ij ↦ ?_⟩, fun ⟨hu₁, hu₂⟩ ↦ ?_⟩
    · have h := congr_fun hx ⟨0, ij⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] at h
      simpa [transFunctionalHessian_apply, Matrix.mulVec, dotProduct, e, A] using h
    · have h := congr_fun hx ⟨1, ij⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] at h
      simpa [transFunctionalHessian_apply, Matrix.mulVec, dotProduct, e, B] using h
    · ext ⟨k, ij⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
      fin_cases k
      · simpa [transFunctionalHessian_apply, Matrix.mulVec, dotProduct, e, A] using congr_fun hu₁ ij
      · simpa [transFunctionalHessian_apply, Matrix.mulVec, dotProduct, e, B] using congr_fun hu₂ ij
  let eKer : LinearMap.ker (W.transFunctionalHessian Ω).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker A.mulVecLin × LinearMap.ker B.mulVecLin :=
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨(e x).1, ((hker_iff x).mp hx).1⟩, ⟨(e x).2, ((hker_iff x).mp hx).2⟩)
      invFun := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦
        ⟨e.symm (u₁, u₂), (hker_iff (e.symm (u₁, u₂))).mpr ⟨hu₁, hu₂⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hker_dim : Module.finrank ℝ (LinearMap.ker (W.transFunctionalHessian Ω).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) +
        Module.finrank ℝ (LinearMap.ker B.mulVecLin) :=
    eKer.finrank_eq.trans Module.finrank_prod
  have hA : A.rank = M 1 * Ω.rank := by
    have hk : LinearMap.ker (W.transFunctionalHessianColBlock Ω 1).mulVecLin =
        LinearMap.ker A.mulVecLin := by
      change LinearMap.ker (blockRows (W.transFunctionalHessianBlock Ω · 1)).mulVecLin = _
      rw [ker_blockRows_mulVecLin]; ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two, A]
    rw [← rank_eq_of_ker_mulVecLin_eq hk, (W.rank_transFunctionalHessianColBlock_two_one Ω).1]
  have hB : B.rank = M 1 * Ω.rank := by
    have hk : LinearMap.ker (W.transFunctionalHessianColBlock Ω 0).mulVecLin =
        LinearMap.ker B.mulVecLin := by
      change LinearMap.ker (blockRows (W.transFunctionalHessianBlock Ω · 0)).mulVecLin = _
      rw [ker_blockRows_mulVecLin]; ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two, B]
    rw [← rank_eq_of_ker_mulVecLin_eq hk, (W.rank_transFunctionalHessianColBlock_two_zero Ω).1]
  have hrnH := (W.transFunctionalHessian Ω).mulVecLin.finrank_range_add_finrank_ker
  have hrnA := A.mulVecLin.finrank_range_add_finrank_ker
  have hrnB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, card_transParamIdx,
    totalParams_def, Fin.sum_univ_two] at hrnH
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrnA
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrnB
  have hrk1 : (W.functionalHessian Ω).rank = 2 * M 1 * Ω.rank := by
    rw [rank_functionalHessian_eq_rank_transFunctionalHessian]
    rw [hker_dim] at hrnH; rw [hA] at hrnA; rw [hB] at hrnB
    have hcard : M 1 * M 0 + M 2 * M 1 = M 0 * M 1 + M 1 * M 2 := by ring
    have h2M : 2 * M 1 * Ω.rank = M 1 * Ω.rank + M 1 * Ω.rank := by ring
    change _ + _ = M 1 * M 0 + M 2 * M 1 at hrnH
    change _ + _ = M 1 * M 2 at hrnA; change _ + _ = M 0 * M 1 at hrnB; omega
  refine ⟨hrk1, hrk1.trans ?_⟩
  have hM : totalHiddenNeurons 2 M = M 1 := by simp [totalHiddenNeurons_def]
  have h2 : 2 * M 1 * Ω.rank = 2 * (minFuncDim 2 M Ω.rank * M 1 +
      minFuncDim 2 M Ω.rank * Ω.rank - minFuncDim 2 M Ω.rank ^ 2) := by
    rw [mul_add_mul_sub_sq_eq_mul_of_min (minFuncDim_two_eq_min Ω), Nat.mul_assoc]
  rw [hM, h2, Nat.mul_sub_left_distrib, Nat.mul_add]; ring_nf

/-! ### 2. Unconditional upper bounds on column-block and full functional Hessian rank -/

private lemma add_sub_sq_eq {q a b : ℕ} (h : q ≤ a) : q * a + b - q ^ 2 + q ^ 2 = q * a + b := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
  rw [show q * (q + d) + b = (q * d + b) + q ^ 2 by ring, Nat.add_sub_cancel]

private lemma mul_self_add_sub_sq {q b : ℕ} : q * q + q * b - q ^ 2 = q * b := by
  rw [show q * q + q * b = q * b + q ^ 2 by ring, Nat.add_sub_cancel]

private lemma add_mul_self_sub_sq {q a : ℕ} : q * a + q * q - q ^ 2 = q * a := by
  rw [show q * a + q * q = q * a + q ^ 2 by ring, Nat.add_sub_cancel]

private lemma kronecker_bound_mono {K d q a b : ℕ} (ha : a ≤ q) (hb : b ≤ q) (hqd : q ≤ d)
    (hqK : q ≤ K) : K * a + d * b - a * b ≤ q * K + q * d - q ^ 2 := by
  have h1 : (K * a + d * b - a * b) + (K - b) * (d - a) = K * d := by
    obtain ⟨da, rfl⟩ := le_iff_exists_add.mp (ha.trans hqd)
    obtain ⟨db, rfl⟩ := le_iff_exists_add.mp (hb.trans hqK)
    rw [show (b + db) * a + (a + da) * b = (b * a + db * a + da * b) + a * b by ring,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
  have h2 : (q * K + q * d - q ^ 2) + (K - q) * (d - q) = K * d := by
    obtain ⟨dd, rfl⟩ := le_iff_exists_add.mp hqd; obtain ⟨dK, rfl⟩ := le_iff_exists_add.mp hqK
    rw [show q * (q + dK) + q * (q + dd) = (q * q + q * dK + q * dd) + q ^ 2 by ring,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
  have := Nat.mul_le_mul (Nat.sub_le_sub_left hb K) (Nat.sub_le_sub_left ha d); omega

private lemma gen_kronecker_eq {M₁ s q : ℕ} (hqs : q ≤ s) (hqM : q ≤ M₁) :
    q * (s - q) + M₁ * q = q * M₁ + q * s - q ^ 2 := by
  obtain ⟨ds, rfl⟩ := le_iff_exists_add.mp hqs; obtain ⟨dM, rfl⟩ := le_iff_exists_add.mp hqM
  rw [Nat.add_sub_cancel_left,
    show q * (q + dM) + q * (q + ds) = (q * ds + (q + dM) * q) + q ^ 2 by ring, Nat.add_sub_cancel]

private lemma gen_kronecker_bound_mono {M₁ s q a b : ℕ} (ha : a ≤ q) (hb : b ≤ q) (hqs : q ≤ s)
    (hqM : q ≤ M₁) : a * (s - b) + M₁ * b ≤ q * M₁ + q * s - q ^ 2 := by
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _).trans ?_
  rw [← gen_kronecker_eq hqs hqM]
  obtain ⟨db, rfl⟩ := le_iff_exists_add.mp hb; obtain ⟨ds, rfl⟩ := le_iff_exists_add.mp hqs
  obtain ⟨dM, rfl⟩ := le_iff_exists_add.mp hqM
  rw [show b + db + ds - b = db + ds by omega, Nat.add_sub_cancel_left]; nlinarith

private lemma rank_le_of_ker_ge {m₁ m₂ c : Type*} [Fintype c]
    {A : Matrix m₁ c ℝ} {B : Matrix m₂ c ℝ}
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) : A.rank ≤ B.rank := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hker; rw [← Matrix.rank] at h1 h2; omega

private lemma rank_blockRows_le_fromRows {ι : Type*} {r : ι → Type*} {p₁ p₂ c : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype c] (R_blk : ∀ i : ι, Matrix (r i) c ℝ)
    (P₁ : Matrix p₁ c ℝ) (P₂ : Matrix p₂ c ℝ)
    (hspan : ∀ i : ι, R_blk i = 0 ∨ (∃ M₁ : Matrix (r i) p₁ ℝ, R_blk i = M₁ * P₁) ∨
      (∃ M₂ : Matrix (r i) p₂ ℝ, R_blk i = M₂ * P₂)) :
    (blockRows R_blk).rank ≤ (Matrix.fromRows P₁ P₂).rank := by
  refine rank_le_of_ker_ge ?_; rw [ker_blockRows_mulVecLin]; refine le_iInf fun i x hx ↦ ?_
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  have hx₁ : P₁ *ᵥ x = 0 := funext fun j ↦ congr_fun hx (Sum.inl j)
  have hx₂ : P₂ *ᵥ x = 0 := funext fun j ↦ congr_fun hx (Sum.inr j)
  rcases hspan i with h0 | ⟨M₁, hM₁⟩ | ⟨M₂, hM₂⟩
  · rw [h0, zero_mulVec]
  · rw [hM₁, ← mulVec_mulVec, hx₁, mulVec_zero]
  · rw [hM₂, ← mulVec_mulVec, hx₂, mulVec_zero]

private lemma rank_blockRows_le_single {ι : Type*} {r : ι → Type*} {p c : Type*}
    [Fintype p] [Fintype c] (R_blk : ∀ i : ι, Matrix (r i) c ℝ) (P : Matrix p c ℝ)
    (hspan : ∀ i : ι, R_blk i = 0 ∨ ∃ M₁ : Matrix (r i) p ℝ, R_blk i = M₁ * P) :
    (blockRows R_blk).rank ≤ P.rank := by
  refine rank_le_of_ker_ge ?_; rw [ker_blockRows_mulVecLin]; refine le_iInf fun i x hx ↦ ?_
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rcases hspan i with h0 | ⟨M₁, hM₁⟩
  · rw [h0, zero_mulVec]
  · rw [hM₁, ← mulVec_mulVec, hx, mulVec_zero]

private lemma rank_colBlock_le_of_zero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    {l : Fin L} (hl0 : l.1 = 0) :
    (W.transFunctionalHessianColBlock Ω l).rank ≤ Ω.rank * M l.succ := by
  let s := Ω.rank
  obtain ⟨C, D, hCD⟩ : ∃ (C : Matrix _ (Fin s) ℝ) (D : Matrix (Fin s) _ ℝ), Ω = C * D :=
    Ω.exists_eq_mul_fin_rank
  let P₂ := (D * W.prefixChainBwd l) ⊗ₖ (1 : Matrix (Fin (M l.succ)) (Fin (M l.succ)) ℝ)
  change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k l)).rank ≤ _
  refine (rank_blockRows_le_single _ P₂ fun k ↦ ?_).trans
    (by simpa [P₂, s, Fintype.card_prod] using P₂.rank_le_card_height)
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · exact absurd hkl (by change ¬ k.1 < l.1; omega)
  · left; exact W.transFunctionalHessianBlock_self Ω k
  · right; exact ⟨(W.suffixChainBwd k * C) ⊗ₖ W.weightChainFwd k.castSucc l.succ hlk, by
      dsimp only [P₂]; rw [transFunctionalHessianBlock_of_gt W Ω hlk, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hCD]; simp only [Matrix.mul_assoc]⟩

private lemma rank_colBlock_le_of_last {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    {l : Fin L} (hll : l.1 + 1 = L) :
    (W.transFunctionalHessianColBlock Ω l).rank ≤ M l.castSucc * Ω.rank := by
  let s := Ω.rank
  obtain ⟨C, D, hCD⟩ : ∃ (C : Matrix _ (Fin s) ℝ) (D : Matrix (Fin s) _ ℝ), Ω = C * D :=
    Ω.exists_eq_mul_fin_rank
  let P₁ := (1 : Matrix (Fin (M l.castSucc)) (Fin (M l.castSucc)) ℝ) ⊗ₖ (Cᵀ * W.suffixChain l)
  change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k l)).rank ≤ _
  refine (rank_blockRows_le_single _ P₁ fun k ↦ ?_).trans
    (by simpa [P₁, s, Fintype.card_prod] using P₁.rank_le_card_height)
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · right; exact ⟨W.weightChainBwd k.succ l.castSucc hkl ⊗ₖ (W.prefixChain k * Dᵀ), by
      dsimp only [P₁]; rw [transFunctionalHessianBlock_of_lt W Ω hkl, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hCD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]⟩
  · left; exact W.transFunctionalHessianBlock_self Ω k
  · exact absurd hlk (by change ¬ l.1 < k.1; have := k.2; omega)

private lemma rank_transFunctionalHessianColBlock_le_of_nonbottleneck {L : ℕ}
    {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (hq : minFuncDim L M Ω.rank = Ω.rank) (l : Fin L) :
    (W.transFunctionalHessianColBlock Ω l).rank ≤ funcColTargetRank L M Ω.rank l := by
  rw [funcColTargetRank_def]; dsimp only; split_ifs with hl0 hll
  · rw [hq, add_mul_self_sub_sq]; exact rank_colBlock_le_of_zero W Ω hl0
  · rw [hq, add_mul_self_sub_sq, Nat.mul_comm]; exact rank_colBlock_le_of_last W Ω hll
  · let s := Ω.rank
    obtain ⟨C, D, hCD⟩ : ∃ (C : Matrix _ (Fin s) ℝ) (D : Matrix (Fin s) _ ℝ), Ω = C * D :=
      Ω.exists_eq_mul_fin_rank
    let P₁ := (1 : Matrix (Fin (M l.castSucc)) (Fin (M l.castSucc)) ℝ) ⊗ₖ (Cᵀ * W.suffixChain l)
    let P₂ := (D * W.prefixChainBwd l) ⊗ₖ (1 : Matrix (Fin (M l.succ)) (Fin (M l.succ)) ℝ)
    change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k l)).rank ≤ _
    refine (rank_blockRows_le_fromRows _ P₁ P₂ fun k ↦ ?_).trans ?_
    · rcases lt_trichotomy k l with hkl | rfl | hlk
      · right; left; exact ⟨W.weightChainBwd _ _ hkl ⊗ₖ (W.prefixChain _ * Dᵀ), by
          dsimp only [P₁]; rw [transFunctionalHessianBlock_of_lt W Ω hkl,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, hCD, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]⟩
      · left; exact W.transFunctionalHessianBlock_self Ω k
      · right; right; exact ⟨(W.suffixChainBwd _ * C) ⊗ₖ W.weightChainFwd _ _ hlk, by
          dsimp only [P₂]; rw [transFunctionalHessianBlock_of_gt W Ω hlk,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, hCD]; simp only [Matrix.mul_assoc]⟩
    · have hZ := rank_fromRows_one_kronecker_kronecker_one
        (Cᵀ * W.suffixChain l) (D * W.prefixChainBwd l)
      rw [Fintype.card_fin, Fintype.card_fin] at hZ; rw [hq]
      exact hZ.le.trans (kronecker_bound_mono (Cᵀ * _).rank_le_height (D * _).rank_le_height
        (hq ▸ minFuncDim_le_layer l.succ) (hq ▸ minFuncDim_le_layer l.castSucc))

private lemma rank_transFunctionalHessianColBlock_le_of_bottleneck {L : ℕ}
    {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    {m : Fin (L + 1)} (hm0 : 0 < m.1) (hmL : m.1 < L)
    (hq : M m = minFuncDim L M Ω.rank) (l : Fin L) :
    (W.transFunctionalHessianColBlock Ω l).rank ≤ funcColTargetRank L M Ω.rank l := by
  let q := minFuncDim L M Ω.rank
  rcases lt_trichotomy m l.castSucc with hml | hmeq | hlm
  · have hl0 : l.1 ≠ 0 := by change m.1 < l.1 at hml; omega
    rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_right_iff.mpr (absurd · hl0)]
    split_ifs with hll
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      obtain rfl : l = Fin.last L' := Fin.ext (by change l.1 = L'; omega)
      let P₁ := W.weightChainBwd m (Fin.last L').castSucc hml.le ⊗ₖ Ωᵀ
      let P₂ := (1 : Matrix (Fin (M (Fin.last L').castSucc)) (Fin (M (Fin.last L').castSucc)) ℝ) ⊗ₖ
        (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ)
      change (blockRows (fun k : Fin (L' + 1) ↦ W.transFunctionalHessianBlock Ω k _)).rank ≤ _
      refine (rank_blockRows_le_fromRows _ P₁ P₂ fun k ↦ ?_).trans ?_
      · rcases lt_trichotomy k (Fin.last L') with hkl | rfl | hlk
        · by_cases hkm : k.succ ≤ m
          · right; left; exact ⟨W.weightChainBwd k.succ m hkm ⊗ₖ W.prefixChain k, by
              dsimp only [P₁]
              rw [transFunctionalHessianBlock_of_lt W Ω hkl, ← Matrix.mul_kronecker_mul,
                W.weightChainBwd_mul hkm hml.le]
              change _ ⊗ₖ (W.prefixChain k * Ωᵀ *
                W.weightChainFwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl) = _
              rw [W.weightChainFwd_self, Matrix.mul_one]⟩
          · right; right
            have hmk : m ≤ k.castSucc := by change ¬ k.1 + 1 ≤ m.1 at hkm; change m.1 ≤ k.1; omega
            exact ⟨W.weightChainBwd k.succ _ hkl ⊗ₖ W.weightChainFwd k.castSucc m hmk, by
              dsimp only [P₂]
              rw [transFunctionalHessianBlock_of_lt W Ω hkl, ← Matrix.mul_kronecker_mul,
                Matrix.mul_one, prefixChain_def, ← W.weightChainFwd_mul (Fin.zero_le m) hmk]
              change _ ⊗ₖ (W.weightChainFwd k.castSucc m hmk *
                W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ *
                W.weightChainFwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl) = _
              rw [W.weightChainFwd_self, Matrix.mul_one, Matrix.mul_assoc]⟩
        · left; exact W.transFunctionalHessianBlock_self Ω _
        · exact absurd hlk (not_lt_of_ge (Fin.le_last k))
      · have hZ := rank_fromRows_kronecker_one_kronecker
          (W.weightChainBwd m (Fin.last L').castSucc hml.le) Ωᵀ
          (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ)
        rw [rank_fromRows_mul_self, Matrix.rank_transpose, Fintype.card_fin] at hZ
        exact hZ.le.trans (gen_kronecker_bound_mono
          ((W.weightChainBwd m _ hml.le).rank_le_height.trans hq.le)
          ((W.weightChainFwd m 0 _ * Ωᵀ).rank_le_height.trans hq.le)
          (minFuncDim_le_s _ M Ω.rank) (minFuncDim_le_layer _))
    · let Q₁ := (1 : Matrix (Fin (M l.castSucc)) (Fin (M l.castSucc)) ℝ) ⊗ₖ
        (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ * W.suffixChain l)
      let Q₂ := W.weightChainBwd m l.castSucc hml.le ⊗ₖ
        (1 : Matrix (Fin (M l.succ)) (Fin (M l.succ)) ℝ)
      change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k l)).rank ≤ _
      refine (rank_blockRows_le_fromRows _ Q₁ Q₂ fun k ↦ ?_).trans ?_
      · rcases lt_trichotomy k l with hkl | rfl | hlk
        · by_cases hkm : k.succ ≤ m
          · right; right; exact ⟨W.weightChainBwd k.succ m hkm ⊗ₖ
              (W.prefixChain k * Ωᵀ * W.suffixChain l), by
              dsimp only [Q₂]; rw [transFunctionalHessianBlock_of_lt W Ω hkl,
                ← Matrix.mul_kronecker_mul, Matrix.mul_one, W.weightChainBwd_mul hkm hml.le]⟩
          · right; left
            have hmk : m ≤ k.castSucc := by change ¬ k.1 + 1 ≤ m.1 at hkm; change m.1 ≤ k.1; omega
            exact ⟨W.weightChainBwd k.succ l.castSucc hkl ⊗ₖ W.weightChainFwd k.castSucc m hmk, by
              dsimp only [Q₁]; rw [transFunctionalHessianBlock_of_lt W Ω hkl,
                ← Matrix.mul_kronecker_mul, Matrix.mul_one, prefixChain_def,
                ← W.weightChainFwd_mul (Fin.zero_le m) hmk]; simp only [Matrix.mul_assoc]⟩
        · left; exact W.transFunctionalHessianBlock_self Ω k
        · right; right; exact ⟨(W.suffixChainBwd k * Ω * W.weightChainBwd 0 m (Fin.zero_le m)) ⊗ₖ
            W.weightChainFwd k.castSucc l.succ hlk, by
            dsimp only [Q₂]; rw [transFunctionalHessianBlock_of_gt W Ω hlk,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, prefixChainBwd_def,
              ← W.weightChainBwd_mul (Fin.zero_le m) hml.le]; simp only [Matrix.mul_assoc]⟩
      · have hZ := rank_fromRows_one_kronecker_kronecker_one
          (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ * W.suffixChain l)
          (W.weightChainBwd m l.castSucc hml.le)
        rw [Fintype.card_fin, Fintype.card_fin] at hZ
        exact hZ.le.trans (kronecker_bound_mono
          ((W.weightChainFwd m 0 _ * Ωᵀ * _).rank_le_height.trans hq.le)
          ((W.weightChainBwd m l.castSucc hml.le).rank_le_height.trans hq.le)
          (minFuncDim_le_layer l.succ) (minFuncDim_le_layer l.castSucc))
  · have hl0 : l.1 ≠ 0 := by have : m.1 = l.1 := congrArg Fin.val hmeq; omega
    have hqm : M l.castSucc = q := by rw [← hmeq, hq]
    rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_right_iff.mpr (absurd · hl0)]
    split_ifs with hll
    · have ht : q * M l.castSucc + q * Ω.rank - q ^ 2 = M l.castSucc * Ω.rank := by
        rw [hqm, mul_self_add_sub_sq]
      exact (rank_colBlock_le_of_last W Ω hll).trans (le_of_eq ht.symm)
    · have hw : (W.transFunctionalHessianColBlock Ω l).rank ≤ M l.castSucc * M l.succ := by
        simpa [Fintype.card_prod] using (W.transFunctionalHessianColBlock Ω l).rank_le_card_width
      have ht : q * M l.castSucc + q * M l.succ - q ^ 2 = M l.castSucc * M l.succ := by
        rw [hqm, mul_self_add_sub_sq]
      exact hw.trans (le_of_eq ht.symm)
  · rcases eq_or_lt_of_le (show l.succ ≤ m from hlm) with hmsucc | hlsuccm
    · have hll : l.1 + 1 ≠ L := by have : l.1 + 1 = m.1 := congrArg Fin.val hmsucc; omega
      have hqm : M l.succ = q := by rw [hmsucc, hq]
      rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_right_iff.mpr (absurd · hll)]
      split_ifs with hl0
      · have ht : q * M l.succ + q * Ω.rank - q ^ 2 = Ω.rank * M l.succ := by
          rw [hqm, mul_self_add_sub_sq, Nat.mul_comm]
        exact (rank_colBlock_le_of_zero W Ω hl0).trans (le_of_eq ht.symm)
      · have hw : (W.transFunctionalHessianColBlock Ω l).rank ≤ M l.castSucc * M l.succ := by
          simpa [Fintype.card_prod] using (W.transFunctionalHessianColBlock Ω l).rank_le_card_width
        have ht : q * M l.castSucc + q * M l.succ - q ^ 2 = M l.castSucc * M l.succ := by
          rw [hqm, add_mul_self_sub_sq, Nat.mul_comm]
        exact hw.trans (le_of_eq ht.symm)
    · have hll : l.1 + 1 ≠ L := by change l.1 + 1 < m.1 at hlsuccm; omega
      rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_right_iff.mpr (absurd · hll)]
      split_ifs with hl0
      · have h0L : 0 < L := Nat.zero_lt_of_lt hmL
        obtain rfl : l = ⟨0, h0L⟩ := Fin.ext hl0
        let R₁ := (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω) ⊗ₖ
          (1 : Matrix (Fin (M (⟨0, h0L⟩ : Fin L).succ))
            (Fin (M (⟨0, h0L⟩ : Fin L).succ)) ℝ)
        let R₂ := Ω ⊗ₖ W.weightChainFwd m (⟨0, h0L⟩ : Fin L).succ hlsuccm.le
        change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k _)).rank ≤ _
        refine (rank_blockRows_le_fromRows _ R₁ R₂ fun k ↦ ?_).trans ?_
        · rcases lt_trichotomy k ⟨0, h0L⟩ with hkl | rfl | hlk
          · exact absurd hkl (by change ¬ k.1 < 0; omega)
          · left; exact W.transFunctionalHessianBlock_self Ω _
          · by_cases hkm : k.succ ≤ m
            · right; left; exact ⟨W.weightChainBwd k.succ m hkm ⊗ₖ
                W.weightChainFwd k.castSucc _ hlk, by
                dsimp only [R₁]
                rw [transFunctionalHessianBlock_of_gt W Ω hlk, ← Matrix.mul_kronecker_mul,
                  Matrix.mul_one, suffixChainBwd_def, ← W.weightChainBwd_mul hkm (Fin.le_last m)]
                change (W.weightChainBwd k.succ m hkm *
                  W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω *
                  W.weightChainBwd 0 0 le_rfl) ⊗ₖ _ = _
                rw [W.weightChainBwd_self, Matrix.mul_one, Matrix.mul_assoc]⟩
            · right; right
              have hmk : m ≤ k.castSucc := by
                change ¬ k.1 + 1 ≤ m.1 at hkm; change m.1 ≤ k.1; omega
              exact ⟨W.suffixChainBwd k ⊗ₖ W.weightChainFwd k.castSucc m hmk, by
                dsimp only [R₂]
                rw [transFunctionalHessianBlock_of_gt W Ω hlk, ← Matrix.mul_kronecker_mul,
                  W.weightChainFwd_mul hlsuccm.le hmk]
                change (W.suffixChainBwd k * Ω * W.weightChainBwd 0 0 le_rfl) ⊗ₖ _ = _
                rw [W.weightChainBwd_self, Matrix.mul_one]⟩
        · have hZ := rank_fromRows_kronecker_one_left
            (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω) Ω
            (W.weightChainFwd m (⟨0, h0L⟩ : Fin L).succ hlsuccm.le)
          rw [rank_fromRows_mul_self, Fintype.card_fin] at hZ
          exact hZ.le.trans (gen_kronecker_bound_mono
            ((W.weightChainFwd m _ hlsuccm.le).rank_le_height.trans hq.le)
            ((W.weightChainBwd m _ _ * Ω).rank_le_height.trans hq.le)
            (minFuncDim_le_s L M Ω.rank) (minFuncDim_le_layer _))
      · let Q₁ := (1 : Matrix (Fin (M l.castSucc)) (Fin (M l.castSucc)) ℝ) ⊗ₖ
          W.weightChainFwd m l.succ hlsuccm.le
        let Q₂ := (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω * W.prefixChainBwd l) ⊗ₖ
          (1 : Matrix (Fin (M l.succ)) (Fin (M l.succ)) ℝ)
        change (blockRows (fun k : Fin L ↦ W.transFunctionalHessianBlock Ω k l)).rank ≤ _
        refine (rank_blockRows_le_fromRows _ Q₁ Q₂ fun k ↦ ?_).trans ?_
        · rcases lt_trichotomy k l with hkl | rfl | hlk
          · right; left; exact ⟨W.weightChainBwd k.succ l.castSucc hkl ⊗ₖ
              (W.prefixChain k * Ωᵀ * W.weightChainFwd (Fin.last L) m (Fin.le_last m)), by
              dsimp only [Q₁]; rw [transFunctionalHessianBlock_of_lt W Ω hkl,
                ← Matrix.mul_kronecker_mul, Matrix.mul_one, suffixChain_def,
                ← W.weightChainFwd_mul hlsuccm.le (Fin.le_last m)]; simp only [Matrix.mul_assoc]⟩
          · left; exact W.transFunctionalHessianBlock_self Ω k
          · by_cases hkm : k.succ ≤ m
            · right; right; exact ⟨W.weightChainBwd k.succ m hkm ⊗ₖ
                W.weightChainFwd k.castSucc l.succ hlk, by
                dsimp only [Q₂]; rw [transFunctionalHessianBlock_of_gt W Ω hlk,
                  ← Matrix.mul_kronecker_mul, Matrix.mul_one, suffixChainBwd_def,
                  ← W.weightChainBwd_mul hkm (Fin.le_last m)]; simp only [Matrix.mul_assoc]⟩
            · right; left
              have hmk : m ≤ k.castSucc := by
                change ¬ k.1 + 1 ≤ m.1 at hkm; change m.1 ≤ k.1; omega
              exact ⟨(W.suffixChainBwd k * Ω * W.prefixChainBwd l) ⊗ₖ
                  W.weightChainFwd k.castSucc m hmk, by
                dsimp only [Q₁]; rw [transFunctionalHessianBlock_of_gt W Ω hlk,
                  ← Matrix.mul_kronecker_mul, Matrix.mul_one, W.weightChainFwd_mul hlsuccm.le hmk]⟩
        · have hZ := rank_fromRows_one_kronecker_kronecker_one
            (W.weightChainFwd m l.succ hlsuccm.le)
            (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω * W.prefixChainBwd l)
          rw [Fintype.card_fin, Fintype.card_fin] at hZ
          exact hZ.le.trans (kronecker_bound_mono
            ((W.weightChainFwd m l.succ hlsuccm.le).rank_le_height.trans hq.le)
            ((W.weightChainBwd m _ _ * Ω * W.prefixChainBwd l).rank_le_height.trans hq.le)
            (minFuncDim_le_layer l.succ) (minFuncDim_le_layer l.castSucc))

/-- **Unconditional column-block rank upper bound for the transposed functional Hessian**. -/
theorem rank_transFunctionalHessianColBlock_le {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (l : Fin L) :
    (W.transFunctionalHessianColBlock Ω l).rank ≤ funcColTargetRank L M Ω.rank l := by
  rcases minFuncDim_eq_rank_or_exists_bottleneck Ω with hq | ⟨m, hm0, hmL, hqm, _⟩
  · exact rank_transFunctionalHessianColBlock_le_of_nonbottleneck W Ω hq l
  · exact rank_transFunctionalHessianColBlock_le_of_bottleneck W Ω hm0 hmL hqm l

private lemma rank_sum_le {ι m n : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix m n ℝ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of `(W.transFunctionalHessian Ω).rank` across its `L` column blocks. -/
theorem rank_transFunctionalHessian_le_sum_colBlock {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    (W.transFunctionalHessian Ω).rank ≤
      ∑ l : Fin L, (W.transFunctionalHessianColBlock Ω l).rank := by
  let P (l : Fin L) : Matrix (Fin (M l.castSucc) × Fin (M l.succ)) (TransParamIdx L M) ℝ :=
    Matrix.of fun pq q ↦ if h : q.1 = l then (if h ▸ q.2 = pq then 1 else 0) else 0
  have hdecomp : W.transFunctionalHessian Ω =
      ∑ l : Fin L, W.transFunctionalHessianColBlock Ω l * P l := by
    ext ⟨k₀, ij₀⟩ ⟨l₀, pq₀⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single l₀]
    · rw [Matrix.mul_apply, Finset.sum_eq_single pq₀]
      · simp [P, transFunctionalHessian_apply]
      · intro pq _ hpq; simp [P, hpq.symm]
      · simp
    · intro l _ hl; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [P, hl.symm]
    · simp
  rw [hdecomp]
  exact (rank_sum_le Finset.univ _).trans
    (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_mul_le_left _ _)

/-- Closed-form sum of `funcColTargetRank L M s l` over all layers `l : Fin L` for $2 \le L$. -/
theorem sum_funcColTargetRank {L : ℕ} (hL : 2 ≤ L) (M : Fin (L + 1) → ℕ) (s : ℕ) :
    ∑ l : Fin L, funcColTargetRank L M s l =
      2 * minFuncDim L M s * totalHiddenNeurons L M + 2 * minFuncDim L M s * s -
        L * minFuncDim L M s ^ 2 := by
  let leftT (l : Fin L) : ℕ := if l.1 = 0 then s else M l.castSucc
  let rightT (l : Fin L) : ℕ := if l.1 + 1 = L then s else M l.succ
  have hterm : ∀ l : Fin L, funcColTargetRank L M s l + minFuncDim L M s ^ 2 =
      minFuncDim L M s * leftT l + minFuncDim L M s * rightT l := fun l ↦ by
    rw [funcColTargetRank_def]; dsimp only [leftT, rightT]
    by_cases hl0 : l.1 = 0
    · have hll : l.1 + 1 ≠ L := by omega
      rw [ite_eq_left_iff.mpr (absurd hl0), ite_eq_left_iff.mpr (absurd hl0),
        ite_eq_right_iff.mpr (absurd · hll), add_sub_sq_eq (minFuncDim_le_layer l.succ),
        Nat.add_comm]
    · rw [ite_eq_right_iff.mpr (absurd · hl0), ite_eq_right_iff.mpr (absurd · hl0)]
      split_ifs <;> exact add_sub_sq_eq (minFuncDim_le_layer l.castSucc)
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hsumL : ∑ l : Fin (L' + 1), leftT l = s + totalHiddenNeurons (L' + 1) M := by
    rw [Fin.sum_univ_succ, totalHiddenNeurons_def]; rfl
  have hsumR : ∑ l : Fin (L' + 1), rightT l = totalHiddenNeurons (L' + 1) M + s := by
    rw [Fin.sum_univ_castSucc, totalHiddenNeurons_def]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [rightT, ne_of_lt j.2]; rfl
    · simp [rightT]
  have htot := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦ hterm l
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumL, hsumR] at htot
  have hrhs : minFuncDim (L' + 1) M s * (s + totalHiddenNeurons (L' + 1) M) +
      minFuncDim (L' + 1) M s * (totalHiddenNeurons (L' + 1) M + s) =
      2 * minFuncDim (L' + 1) M s * totalHiddenNeurons (L' + 1) M +
        2 * minFuncDim (L' + 1) M s * s := by ring
  rw [hrhs] at htot; omega

/-- **Unconditional upper bound on the full functional Hessian rank** ($2 \le L$). -/
theorem rank_functionalHessian_le {L : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    (W.functionalHessian Ω).rank ≤
      2 * minFuncDim L M Ω.rank * totalHiddenNeurons L M +
        2 * minFuncDim L M Ω.rank * Ω.rank - L * minFuncDim L M Ω.rank ^ 2 := by
  rw [rank_functionalHessian_eq_rank_transFunctionalHessian, ← sum_funcColTargetRank hL M Ω.rank]
  exact (W.rank_transFunctionalHessian_le_sum_colBlock Ω).trans
    (Finset.sum_le_sum fun l _ ↦ W.rank_transFunctionalHessianColBlock_le Ω l)

/-! ### 3. Exact column-block rank equalities and alignment sharpness -/

private lemma rank_block_le_colBlock {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    (W.transFunctionalHessianBlock Ω k l).rank ≤ (W.transFunctionalHessianColBlock Ω l).rank :=
  Matrix.rank_submatrix_le (W.transFunctionalHessianColBlock Ω l) (fun ij ↦ ⟨k, ij⟩) id

private lemma rank_fromRows_blocks_le_colBlock {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k₁ k₂ l : Fin L) :
    (Matrix.fromRows (W.transFunctionalHessianBlock Ω k₁ l)
      (W.transFunctionalHessianBlock Ω k₂ l)).rank ≤
      (W.transFunctionalHessianColBlock Ω l).rank := by
  have hsub : Matrix.fromRows (W.transFunctionalHessianBlock Ω k₁ l)
      (W.transFunctionalHessianBlock Ω k₂ l) =
      (W.transFunctionalHessianColBlock Ω l).submatrix
        (Sum.elim (fun ij ↦ ⟨k₁, ij⟩) (fun ij ↦ ⟨k₂, ij⟩)) id := by ext (_ | _) _ <;> rfl
  rw [hsub]; exact Matrix.rank_submatrix_le _ _ _

private lemma rank_fromRows_mul_left_congr {r₁ r₂ p₁ p₂ c : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype c]
    {L₁ : Matrix r₁ p₁ ℝ} {L₂ : Matrix r₂ p₂ ℝ} (P₁ : Matrix p₁ c ℝ) (P₂ : Matrix p₂ c ℝ)
    (hL₁ : L₁.rank = Fintype.card p₁) (hL₂ : L₂.rank = Fintype.card p₂) :
    (Matrix.fromRows (L₁ * P₁) (L₂ * P₂)).rank = (Matrix.fromRows P₁ P₂).rank := by
  refine le_antisymm (rank_le_of_ker_ge fun x hx ↦ ?_) (rank_le_of_ker_ge fun x hx ↦ ?_)
  · simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have hx₁ : P₁ *ᵥ x = 0 := funext fun j ↦ congr_fun hx (Sum.inl j)
    have hx₂ : P₂ *ᵥ x = 0 := funext fun j ↦ congr_fun hx (Sum.inr j)
    ext (j | j) <;> simp [fromRows_mulVec, ← mulVec_mulVec, hx₁, hx₂]
  · simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have hinj₁ := (L₁.rank_eq_card_iff_mulVec_injective).mp hL₁
    have hinj₂ := (L₂.rank_eq_card_iff_mulVec_injective).mp hL₂
    have hp₁ : P₁ *ᵥ x = 0 := hinj₁ (by
      rw [mulVec_mulVec, mulVec_zero]; exact funext fun j ↦ congr_fun hx (Sum.inl j))
    have hp₂ : P₂ *ᵥ x = 0 := hinj₂ (by
      rw [mulVec_mulVec, mulVec_zero]; exact funext fun j ↦ congr_fun hx (Sum.inr j))
    ext (j | j) <;> simp [fromRows_mulVec, hp₁, hp₂]

private lemma le_rank_colBlock_interior {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    {l' : ℕ} (hl' : l' + 2 < L) :
    let l : Fin L := ⟨l' + 1, by omega⟩
    let k₁ : Fin L := ⟨l', by omega⟩
    let k₂ : Fin L := ⟨l' + 2, hl'⟩
    let r₁ := (W.prefixChain k₁ * Ωᵀ * W.suffixChain l).rank
    let r₂ := (W.suffixChainBwd k₂ * Ω * W.prefixChainBwd l).rank
    M l.castSucc * r₁ + M l.succ * r₂ - r₁ * r₂ ≤
      (W.transFunctionalHessianColBlock Ω l).rank := by
  intro l k₁ k₂ r₁ r₂
  have hkl : k₁ < l := by change l' < l' + 1; omega
  have hlk : l < k₂ := by change l' + 1 < l' + 2; omega
  have hB₁ : W.transFunctionalHessianBlock Ω k₁ l =
      (1 : Matrix (Fin (M l.castSucc)) (Fin (M l.castSucc)) ℝ) ⊗ₖ
        (W.prefixChain k₁ * Ωᵀ * W.suffixChain l) := by
    rw [transFunctionalHessianBlock_of_lt W Ω hkl]
    change W.weightChainBwd l.castSucc l.castSucc hkl ⊗ₖ _ = _; rw [W.weightChainBwd_self]
  have hB₂ : W.transFunctionalHessianBlock Ω k₂ l =
      (W.suffixChainBwd k₂ * Ω * W.prefixChainBwd l) ⊗ₖ
        (1 : Matrix (Fin (M l.succ)) (Fin (M l.succ)) ℝ) := by
    rw [transFunctionalHessianBlock_of_gt W Ω hlk]
    change _ ⊗ₖ W.weightChainFwd l.succ l.succ hlk = _; rw [W.weightChainFwd_self]
  have hsub := W.rank_fromRows_blocks_le_colBlock Ω k₁ k₂ l
  rwa [hB₁, hB₂, rank_fromRows_one_kronecker_kronecker_one, Fintype.card_fin, Fintype.card_fin]
    at hsub

/-- **Exact column-block rank equality in the non-bottleneck regime**
($\mathrm{minFuncDim}(L, M, \mathrm{rank}(\Omega)) = \mathrm{rank}(\Omega)$): for $2 \le L$, if
$\mathrm{rank}(W^{2:L} \Omega) = \mathrm{rank}(\Omega)$ and
$\mathrm{rank}(\Omega W^{1:L-1}) = \mathrm{rank}(\Omega)$, then every column block `l : Fin L` has
rank equal to `funcColTargetRank L M Ω.rank l`. -/
theorem rank_transFunctionalHessianColBlock_eq_of_nonbottleneck {L : ℕ} (hL : 2 ≤ L)
    {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (hq : minFuncDim L M Ω.rank = Ω.rank)
    (hbwd : (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _) * Ω).rank =
      Ω.rank)
    (hfwd : (Ω * W.prefixChainBwd ⟨L - 1, by omega⟩).rank = Ω.rank) (l : Fin L) :
    (W.transFunctionalHessianColBlock Ω l).rank = funcColTargetRank L M Ω.rank l := by
  refine le_antisymm (W.rank_transFunctionalHessianColBlock_le Ω l) ?_
  let s := Ω.rank
  obtain ⟨C, D, hCD⟩ : ∃ (C : Matrix _ (Fin s) ℝ) (D : Matrix (Fin s) _ ℝ), Ω = C * D :=
    Ω.exists_eq_mul_fin_rank
  have hsuf : ∀ k : Fin L, (W.suffixChainBwd k * C).rank = Fintype.card (Fin s) := fun k ↦ by
    rw [Fintype.card_fin]; refine le_antisymm (_ * C).rank_le_width ?_
    have hle : (⟨0, by omega⟩ : Fin L).succ ≤ k.succ := by change 1 ≤ k.1 + 1; omega
    calc s = (W.weightChainBwd _ k.succ hle * ((W.suffixChainBwd k * C) * D)).rank := by
          rw [Matrix.mul_assoc (W.suffixChainBwd k) C D, ← hCD, ← Matrix.mul_assoc,
            suffixChainBwd_def, W.weightChainBwd_mul hle (Fin.le_last _), hbwd]
      _ ≤ ((W.suffixChainBwd k * C) * D).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (W.suffixChainBwd k * C).rank := Matrix.rank_mul_le_left _ _
  have hpre : ∀ k : Fin L, (D * W.prefixChainBwd k).rank = Fintype.card (Fin s) := fun k ↦ by
    rw [Fintype.card_fin]; refine le_antisymm (D * _).rank_le_height ?_
    have hle : k.castSucc ≤ (⟨L - 1, by omega⟩ : Fin L).castSucc := by
      change k.1 ≤ L - 1; have := k.2; omega
    calc s = ((C * (D * W.prefixChainBwd k)) * W.weightChainBwd k.castSucc _ hle).rank := by
          rw [← Matrix.mul_assoc, ← hCD, Matrix.mul_assoc, prefixChainBwd_def W k,
            W.weightChainBwd_mul (Fin.zero_le _) hle, ← prefixChainBwd_def, hfwd]
      _ ≤ (C * (D * W.prefixChainBwd k)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (D * W.prefixChainBwd k).rank := Matrix.rank_mul_le_right _ _
  have hgt_rk : ∀ a b : Fin L, (W.suffixChainBwd a * Ω * W.prefixChainBwd b).rank = s :=
    fun a b ↦ by
      rw [hCD, show W.suffixChainBwd a * (C * D) * W.prefixChainBwd b =
        (W.suffixChainBwd a * C) * (D * W.prefixChainBwd b) by simp only [Matrix.mul_assoc],
        rank_mul_eq_left_of_rank_eq_card _ (hpre b), hsuf a, Fintype.card_fin]
  have hlt_rk : ∀ a b : Fin L, (W.prefixChain a * Ωᵀ * W.suffixChain b).rank = s := fun a b ↦ by
    rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_mul, transpose_suffixChain,
      Matrix.transpose_transpose, transpose_prefixChain, ← Matrix.mul_assoc, hgt_rk b a]
  by_cases hl0 : l.1 = 0
  · have h0L : 0 < L := Nat.zero_lt_of_lt hL
    obtain rfl : l = ⟨0, h0L⟩ := Fin.ext hl0
    rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_left_iff.mpr (absurd rfl), hq,
      add_mul_self_sub_sq]
    let k₂ : Fin L := ⟨1, by omega⟩
    have hlk : (⟨0, h0L⟩ : Fin L) < k₂ := by change 0 < 1; omega
    have hblk := W.rank_block_le_colBlock Ω k₂ ⟨0, h0L⟩
    rw [transFunctionalHessianBlock_of_gt W Ω hlk] at hblk
    change (_ ⊗ₖ W.weightChainFwd k₂.castSucc k₂.castSucc hlk).rank ≤ _ at hblk
    rwa [W.weightChainFwd_self, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin,
      hgt_rk k₂ _] at hblk
  · by_cases hll : l.1 + 1 = L
    · obtain ⟨L'', rfl⟩ : ∃ L'', L = L'' + 2 := ⟨L - 2, by omega⟩
      obtain rfl : l = Fin.last (L'' + 1) := Fin.ext (by change l.1 = L'' + 1; omega)
      rw [funcColTargetRank_def]; dsimp only
      rw [ite_eq_right_iff.mpr (absurd · hl0), ite_eq_left_iff.mpr (absurd hll), hq,
        add_mul_self_sub_sq, Nat.mul_comm]
      let k₁ : Fin (L'' + 2) := ⟨L'', by omega⟩
      have hkl : k₁ < Fin.last (L'' + 1) := by change L'' < L'' + 1; omega
      have hblk := W.rank_block_le_colBlock Ω k₁ (Fin.last (L'' + 1))
      rw [transFunctionalHessianBlock_of_lt W Ω hkl] at hblk
      change (W.weightChainBwd k₁.succ k₁.succ hkl ⊗ₖ _).rank ≤ _ at hblk
      rwa [W.weightChainBwd_self, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin,
        hlt_rk k₁ _] at hblk
    · obtain ⟨l', hl'⟩ : ∃ l', l.1 = l' + 1 := ⟨l.1 - 1, by omega⟩
      have hl'2 : l' + 2 < L := by have := l.2; omega
      have hl'1 : l' + 1 < L := Nat.lt_of_succ_lt hl'2
      obtain rfl : l = ⟨l' + 1, hl'1⟩ := Fin.ext hl'
      rw [funcColTargetRank_def]; dsimp only
      rw [ite_eq_right_iff.mpr (absurd · hl0), ite_eq_right_iff.mpr (absurd · hll), hq]
      have hsub := W.le_rank_colBlock_interior Ω hl'2
      dsimp only at hsub; rw [hlt_rk, hgt_rk] at hsub
      have ht : s * M (⟨l' + 1, hl'1⟩ : Fin L).castSucc +
          s * M (⟨l' + 1, hl'1⟩ : Fin L).succ - s ^ 2 =
          M (⟨l' + 1, hl'1⟩ : Fin L).castSucc * s +
            M (⟨l' + 1, hl'1⟩ : Fin L).succ * s - s * s := by
        rw [Nat.mul_comm s, Nat.mul_comm s, sq]
      exact (le_of_eq ht).trans hsub

private lemma rank_eq_of_defeq {r₁ r₂ c₁ c₂ : Type} [inst₁ : Fintype c₁] [inst₂ : Fintype c₂]
    (A : Matrix r₁ c₁ ℝ) (B : Matrix r₂ c₂ ℝ) (hr : r₁ = r₂) (hc : c₁ = c₂)
    (h : ∀ (i : r₁) (j : c₁), A i j = B (cast hr i) (cast hc j)) : A.rank = B.rank := by
  subst hr; subst hc; obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  congr 1; ext i j; exact h i j

/-- **Exact column-block rank equality in the hidden-bottleneck regime**
($M_m = \mathrm{minFuncDim}(L, M, \mathrm{rank}(\Omega))$, $0 < m < L$): for $2 \le L$, under
maximal contiguous chain rank on `W` and maximal rank $M_m$ of the two endpoint chains through
$\Omega$ at layer $m$, every column block `l : Fin L` has rank `funcColTargetRank L M Ω.rank l`. -/
theorem rank_transFunctionalHessianColBlock_eq_of_bottleneck {L : ℕ} (hL : 2 ≤ L)
    {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    {m : Fin (L + 1)} (hm0 : 0 < m.1) (hmL : m.1 < L) (hq : M m = minFuncDim L M Ω.rank)
    (hchain : ∀ (i j : Fin (L + 1)) (hij : i ≤ j),
      (W.weightChainFwd j i hij).rank = (Finset.Icc i j).inf' ⟨i, Finset.left_mem_Icc.mpr hij⟩ M)
    (hΩ₁ : (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω *
      W.prefixChainBwd ⟨L - 1, by omega⟩).rank = M m)
    (hΩ₂ : (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _) * Ω *
      W.weightChainBwd 0 m (Fin.zero_le m)).rank = M m) (l : Fin L) :
    (W.transFunctionalHessianColBlock Ω l).rank = funcColTargetRank L M Ω.rank l := by
  refine le_antisymm (W.rank_transFunctionalHessianColBlock_le Ω l) ?_
  let q := minFuncDim L M Ω.rank
  have hcrk : ∀ {i j : Fin (L + 1)} (hij : i ≤ j), m ∈ Finset.Icc i j →
      (W.weightChainFwd j i hij).rank = q := fun {i j} hij hmij ↦ by
    rw [hchain i j hij]
    exact le_antisymm ((Finset.inf'_le M hmij).trans hq.le)
      (Finset.le_inf' _ _ fun t _ ↦ minFuncDim_le_layer t)
  have hΩ₁_at : ∀ k : Fin L, (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω *
      W.prefixChainBwd k).rank = q := fun k ↦ by
    refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans
      ((W.weightChainBwd m _ _ * Ω).rank_le_height.trans hq.le)) ?_
    have hle : k.castSucc ≤ (⟨L - 1, by omega⟩ : Fin L).castSucc := by
      change k.1 ≤ L - 1; have := k.2; omega
    calc q = (W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω *
            W.prefixChainBwd ⟨L - 1, by omega⟩).rank := hq.symm.trans hΩ₁.symm
      _ = ((W.weightChainBwd m (Fin.last L) (Fin.le_last m) * Ω * W.prefixChainBwd k) *
            W.weightChainBwd k.castSucc _ hle).rank := by
          rw [Matrix.mul_assoc (_ * Ω), prefixChainBwd_def W k,
            W.weightChainBwd_mul (Fin.zero_le _) hle, ← prefixChainBwd_def]
      _ ≤ _ := Matrix.rank_mul_le_left _ _
  have hΩ₂_at : ∀ k : Fin L, (W.suffixChainBwd k * Ω *
      W.weightChainBwd 0 m (Fin.zero_le m)).rank = q := fun k ↦ by
    refine le_antisymm ((W.suffixChainBwd k * Ω * _).rank_le_width.trans hq.le) ?_
    have hle : (⟨0, by omega⟩ : Fin L).succ ≤ k.succ := by change 1 ≤ k.1 + 1; omega
    calc q = (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _) * Ω *
            W.weightChainBwd 0 m (Fin.zero_le m)).rank := hq.symm.trans hΩ₂.symm
      _ = (W.weightChainBwd _ k.succ hle *
            (W.suffixChainBwd k * Ω * W.weightChainBwd 0 m (Fin.zero_le m))).rank := by
          rw [suffixChainBwd_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            W.weightChainBwd_mul hle (Fin.le_last _)]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  have hrk_ge_m : ∀ (a b : Fin L) (hmb : m ≤ b.castSucc),
      (W.suffixChainBwd a * Ω * W.prefixChainBwd b).rank = q := fun a b hmb ↦ by
    rw [prefixChainBwd_def, ← W.weightChainBwd_mul (Fin.zero_le m) hmb, ← Matrix.mul_assoc,
      rank_mul_eq_left_of_rank_eq_card _
        (by rw [← Matrix.rank_transpose, transpose_weightChainBwd, Fintype.card_fin,
          hcrk hmb (Finset.mem_Icc.mpr ⟨le_rfl, hmb⟩), hq]), hΩ₂_at a]
  have hrk_le_m : ∀ (a b : Fin L) (ham : a.succ ≤ m),
      (W.suffixChainBwd a * Ω * W.prefixChainBwd b).rank = q := fun a b ham ↦ by
    rw [suffixChainBwd_def, ← W.weightChainBwd_mul ham (Fin.le_last m), Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.rank_mul_eq_right_of_rank_eq_card _ _
        (by rw [← Matrix.rank_transpose, transpose_weightChainBwd, Fintype.card_fin,
          hcrk ham (Finset.mem_Icc.mpr ⟨ham, le_rfl⟩), hq]), ← Matrix.mul_assoc, hΩ₁_at b]
  have htr_rk : ∀ a b : Fin L, (W.prefixChain a * Ωᵀ * W.suffixChain b).rank =
      (W.suffixChainBwd b * Ω * W.prefixChainBwd a).rank := fun a b ↦ by
    rw [← Matrix.rank_transpose (W.prefixChain a * _ * _), Matrix.transpose_mul,
      Matrix.transpose_mul, transpose_suffixChain, Matrix.transpose_transpose,
      transpose_prefixChain, Matrix.mul_assoc]
  by_cases hl0 : l.1 = 0
  · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h0L : 0 < L' + 1 := Nat.zero_lt_succ L'
    obtain rfl : l = ⟨0, h0L⟩ := Fin.ext hl0
    rw [funcColTargetRank_def]; dsimp only; rw [ite_eq_left_iff.mpr (absurd rfl)]
    have hm1 : (⟨0, h0L⟩ : Fin (L' + 1)).succ ≤ m := by change 1 ≤ m.1; omega
    let k₂ : Fin (L' + 1) := Fin.last L'
    have hk₂l : (⟨0, h0L⟩ : Fin (L' + 1)) < k₂ := by change 0 < L'; omega
    have hlast_one : W.weightChainBwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl * Ω *
        W.weightChainBwd 0 0 le_rfl = Ω := by
      rw [W.weightChainBwd_self, W.weightChainBwd_self, Matrix.one_mul, Matrix.mul_one]
    rcases eq_or_lt_of_le hm1 with hmeq | hmlt
    · have hblk := W.rank_block_le_colBlock Ω k₂ ⟨0, h0L⟩
      have hrk_eq : (W.transFunctionalHessianBlock Ω k₂ ⟨0, h0L⟩).rank =
          (Ω ⊗ₖ W.weightChainFwd k₂.castSucc (⟨0, h0L⟩ : Fin (L' + 1)).succ hk₂l).rank :=
        rank_eq_of_defeq _ _ rfl rfl fun ij pq ↦ by
          rw [transFunctionalHessianBlock_of_gt W Ω hk₂l]
          change ((W.weightChainBwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl * Ω *
            W.weightChainBwd 0 0 le_rfl) ⊗ₖ
            W.weightChainFwd k₂.castSucc (⟨0, h0L⟩ : Fin (L' + 1)).succ hk₂l) ij pq = _
          rw [hlast_one]; rfl
      rw [hrk_eq, Matrix.rank_kronecker,
        hcrk hk₂l (Finset.mem_Icc.mpr ⟨hmeq.le, by change m.1 ≤ L'; omega⟩)] at hblk
      have hqm : M (⟨0, h0L⟩ : Fin (L' + 1)).succ = q := by rw [hmeq, hq]
      have ht : q * M (⟨0, h0L⟩ : Fin (L' + 1)).succ + q * Ω.rank - q ^ 2 = Ω.rank * q := by
        rw [hqm, mul_self_add_sub_sq, Nat.mul_comm]
      exact (le_of_eq ht).trans hblk
    · let k₁ : Fin (L' + 1) := ⟨1, by omega⟩
      let I_succ : Matrix (Fin (M (⟨0, h0L⟩ : Fin (L' + 1)).succ))
          (Fin (M (⟨0, h0L⟩ : Fin (L' + 1)).succ)) ℝ := 1
      have hk₁l : (⟨0, h0L⟩ : Fin (L' + 1)) < k₁ := by change 0 < 1; omega
      have hkm : k₁.succ ≤ m := by change 2 ≤ m.1; change 1 < m.1 at hmlt; omega
      have hmk : m ≤ k₂.castSucc := by change m.1 ≤ L'; omega
      let B₁ := (W.weightChainBwd k₁.succ m hkm ⊗ₖ I_succ) *
        ((W.weightChainBwd m (Fin.last (L' + 1)) (Fin.le_last m) * Ω) ⊗ₖ I_succ)
      let B₂ := ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ
        W.weightChainFwd k₂.castSucc m hmk) *
        (Ω ⊗ₖ W.weightChainFwd m (⟨0, h0L⟩ : Fin (L' + 1)).succ hm1)
      have hrk_eq : (Matrix.fromRows (W.transFunctionalHessianBlock Ω k₁ ⟨0, h0L⟩)
          (W.transFunctionalHessianBlock Ω k₂ ⟨0, h0L⟩)).rank = (Matrix.fromRows B₁ B₂).rank :=
        rank_eq_of_defeq _ _ rfl rfl fun i pq ↦ by
          rcases i with ij | ij
          · have h1 : B₁ =
                (W.weightChainBwd k₁.succ (Fin.last (L' + 1)) (Fin.le_last _) * Ω) ⊗ₖ I_succ := by
              dsimp only [B₁, I_succ]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
                ← Matrix.mul_assoc, W.weightChainBwd_mul hkm (Fin.le_last m)]
            change W.transFunctionalHessianBlock Ω k₁ ⟨0, h0L⟩ ij pq = B₁ ij pq
            rw [h1, transFunctionalHessianBlock_of_gt W Ω hk₁l]; dsimp only [I_succ]
            change ((W.weightChainBwd k₁.succ (Fin.last (L' + 1)) (Fin.le_last _) * Ω *
              W.weightChainBwd 0 0 le_rfl) ⊗ₖ
              W.weightChainFwd (⟨0, h0L⟩ : Fin (L' + 1)).succ
                (⟨0, h0L⟩ : Fin (L' + 1)).succ le_rfl) ij pq = _
            rw [W.weightChainBwd_self, Matrix.mul_one, W.weightChainFwd_self]
          · have h2 : B₂ =
                Ω ⊗ₖ W.weightChainFwd k₂.castSucc (⟨0, h0L⟩ : Fin (L' + 1)).succ hk₂l := by
              dsimp only [B₂]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
                W.weightChainFwd_mul hm1 hmk]
            change W.transFunctionalHessianBlock Ω k₂ ⟨0, h0L⟩ ij pq = B₂ ij pq
            rw [h2, transFunctionalHessianBlock_of_gt W Ω hk₂l]
            change ((W.weightChainBwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl * Ω *
              W.weightChainBwd 0 0 le_rfl) ⊗ₖ
              W.weightChainFwd k₂.castSucc (⟨0, h0L⟩ : Fin (L' + 1)).succ hk₂l) ij pq = _
            rw [hlast_one]
      have hL₁ : (W.weightChainBwd k₁.succ m hkm ⊗ₖ I_succ).rank =
          Fintype.card (Fin (M m) × Fin (M (⟨0, h0L⟩ : Fin (L' + 1)).succ)) :=
        rank_kronecker_one_eq_card_of_rank_eq_card _
          (by rw [← Matrix.rank_transpose, transpose_weightChainBwd, Fintype.card_fin,
            hcrk hkm (Finset.mem_Icc.mpr ⟨hkm, le_rfl⟩), hq])
      have hL₂ : ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ
          W.weightChainFwd k₂.castSucc m hmk).rank =
          Fintype.card (Fin (M (Fin.last (L' + 1))) × Fin (M m)) :=
        rank_one_kronecker_eq_card_of_rank_eq_card _
          (by rw [Fintype.card_fin, hcrk hmk (Finset.mem_Icc.mpr ⟨le_rfl, hmk⟩), hq])
      have hBrk : (W.weightChainBwd m (Fin.last (L' + 1)) (Fin.le_last m) * Ω).rank = q :=
        le_antisymm ((W.weightChainBwd m _ _ * Ω).rank_le_height.trans hq.le)
          ((hΩ₁_at k₂).symm.trans_le (Matrix.rank_mul_le_left _ _))
      have hsub := W.rank_fromRows_blocks_le_colBlock Ω k₁ k₂ ⟨0, h0L⟩
      rw [hrk_eq, rank_fromRows_mul_left_congr _ _ hL₁ hL₂, rank_fromRows_kronecker_one_left,
        rank_fromRows_mul_self, Fintype.card_fin, hBrk,
        hcrk hm1 (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩),
        gen_kronecker_eq (minFuncDim_le_s _ M Ω.rank) (minFuncDim_le_layer _)] at hsub
      exact hsub
  · by_cases hll : l.1 + 1 = L
    · obtain ⟨L'', rfl⟩ : ∃ L'', L = L'' + 2 := ⟨L - 2, by omega⟩
      obtain rfl : l = Fin.last (L'' + 1) := Fin.ext (by change l.1 = L'' + 1; omega)
      rw [funcColTargetRank_def]; dsimp only
      rw [ite_eq_right_iff.mpr (absurd · hl0), ite_eq_left_iff.mpr (absurd hll)]
      let k₁ : Fin (L'' + 2) := ⟨0, by omega⟩
      have hk₁l : k₁ < Fin.last (L'' + 1) := by change 0 < L'' + 1; omega
      have hml : m ≤ (Fin.last (L'' + 1)).castSucc := by change m.1 ≤ L'' + 1; omega
      have hlast_tr : W.weightChainFwd 0 0 le_rfl * Ωᵀ *
          W.weightChainFwd (Fin.last (L'' + 2)) (Fin.last (L'' + 2)) le_rfl = Ωᵀ := by
        rw [W.weightChainFwd_self, W.weightChainFwd_self, Matrix.one_mul, Matrix.mul_one]
      rcases eq_or_lt_of_le hml with hmeq | hmlt
      · have hblk := W.rank_block_le_colBlock Ω k₁ (Fin.last (L'' + 1))
        have hrk_eq : (W.transFunctionalHessianBlock Ω k₁ (Fin.last (L'' + 1))).rank =
            (W.weightChainBwd k₁.succ (Fin.last (L'' + 1)).castSucc hk₁l ⊗ₖ Ωᵀ).rank :=
          rank_eq_of_defeq _ _ rfl rfl fun ij pq ↦ by
            rw [transFunctionalHessianBlock_of_lt W Ω hk₁l]
            change (W.weightChainBwd k₁.succ (Fin.last (L'' + 1)).castSucc hk₁l ⊗ₖ
              (W.weightChainFwd 0 0 le_rfl * Ωᵀ *
                W.weightChainFwd (Fin.last (L'' + 2)) (Fin.last (L'' + 2)) le_rfl)) ij pq = _
            rw [hlast_tr]; rfl
        rw [hrk_eq, Matrix.rank_kronecker, Matrix.rank_transpose,
          ← Matrix.rank_transpose (W.weightChainBwd k₁.succ (Fin.last (L'' + 1)).castSucc hk₁l),
          transpose_weightChainBwd,
          hcrk hk₁l (Finset.mem_Icc.mpr ⟨by change 1 ≤ m.1; omega, hmeq.le⟩)] at hblk
        have hqm : M (Fin.last (L'' + 1)).castSucc = q := by rw [← hmeq, hq]
        have ht : q * M (Fin.last (L'' + 1)).castSucc + q * Ω.rank - q ^ 2 = q * Ω.rank := by
          rw [hqm, mul_self_add_sub_sq]
        exact (le_of_eq ht).trans hblk
      · let k₂ : Fin (L'' + 2) := ⟨L'', by omega⟩
        let I₀ : Matrix (Fin (M 0)) (Fin (M 0)) ℝ := 1
        let I_cast : Matrix (Fin (M (Fin.last (L'' + 1)).castSucc))
            (Fin (M (Fin.last (L'' + 1)).castSucc)) ℝ := 1
        have hk₂l : k₂ < Fin.last (L'' + 1) := by change L'' < L'' + 1; omega
        have hkm : k₁.succ ≤ m := by change 1 ≤ m.1; omega
        have hmk : m ≤ k₂.castSucc := by change m.1 ≤ L''; change m.1 < L'' + 1 at hmlt; omega
        let B₁ := (W.weightChainBwd k₁.succ m hkm ⊗ₖ I₀) *
          (W.weightChainBwd m (Fin.last (L'' + 1)).castSucc hmlt.le ⊗ₖ Ωᵀ)
        let B₂ := (I_cast ⊗ₖ W.weightChainFwd k₂.castSucc m hmk) *
          (I_cast ⊗ₖ (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ))
        have hrk_eq : (Matrix.fromRows (W.transFunctionalHessianBlock Ω k₁ (Fin.last (L'' + 1)))
            (W.transFunctionalHessianBlock Ω k₂ (Fin.last (L'' + 1)))).rank =
            (Matrix.fromRows B₁ B₂).rank :=
          rank_eq_of_defeq _ _ rfl rfl fun i pq ↦ by
            rcases i with ij | ij
            · have h1 : B₁ = W.weightChainBwd k₁.succ (Fin.last (L'' + 1)).castSucc hk₁l ⊗ₖ Ωᵀ := by
                dsimp only [B₁, I₀]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
                  W.weightChainBwd_mul hkm hmlt.le]
              change W.transFunctionalHessianBlock Ω k₁ (Fin.last (L'' + 1)) ij pq = B₁ ij pq
              rw [h1, transFunctionalHessianBlock_of_lt W Ω hk₁l]
              change (W.weightChainBwd k₁.succ (Fin.last (L'' + 1)).castSucc hk₁l ⊗ₖ
                (W.weightChainFwd 0 0 le_rfl * Ωᵀ *
                  W.weightChainFwd (Fin.last (L'' + 2)) (Fin.last (L'' + 2)) le_rfl)) ij pq = _
              rw [hlast_tr]
            · have h2 : B₂ = I_cast ⊗ₖ (W.weightChainFwd k₂.castSucc 0 (Fin.zero_le _) * Ωᵀ) := by
                dsimp only [B₂, I_cast]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
                  ← Matrix.mul_assoc, W.weightChainFwd_mul (Fin.zero_le m) hmk]
              change W.transFunctionalHessianBlock Ω k₂ (Fin.last (L'' + 1)) ij pq = B₂ ij pq
              rw [h2, transFunctionalHessianBlock_of_lt W Ω hk₂l]; dsimp only [I_cast]
              change (W.weightChainBwd (Fin.last (L'' + 1)).castSucc
                (Fin.last (L'' + 1)).castSucc le_rfl ⊗ₖ
                (W.weightChainFwd k₂.castSucc 0 (Fin.zero_le _) * Ωᵀ *
                  W.weightChainFwd (Fin.last (L'' + 2)) (Fin.last (L'' + 2)) le_rfl)) ij pq = _
              rw [W.weightChainBwd_self, W.weightChainFwd_self, Matrix.mul_one]
        have hL₁ : (W.weightChainBwd k₁.succ m hkm ⊗ₖ I₀).rank =
            Fintype.card (Fin (M m) × Fin (M 0)) :=
          rank_kronecker_one_eq_card_of_rank_eq_card _
            (by rw [← Matrix.rank_transpose, transpose_weightChainBwd, Fintype.card_fin,
              hcrk hkm (Finset.mem_Icc.mpr ⟨hkm, le_rfl⟩), hq])
        have hL₂ : (I_cast ⊗ₖ W.weightChainFwd k₂.castSucc m hmk).rank =
            Fintype.card (Fin (M (Fin.last (L'' + 1)).castSucc) × Fin (M m)) :=
          rank_one_kronecker_eq_card_of_rank_eq_card _
            (by rw [Fintype.card_fin, hcrk hmk (Finset.mem_Icc.mpr ⟨le_rfl, hmk⟩), hq])
        have hBrk : (W.weightChainFwd m 0 (Fin.zero_le m) * Ωᵀ).rank = q := by
          have h2 := hΩ₂_at (Fin.last (L'' + 1))
          change (W.weightChainBwd (Fin.last (L'' + 2)) (Fin.last (L'' + 2)) le_rfl * Ω *
            W.weightChainBwd 0 m (Fin.zero_le m)).rank = q at h2
          rwa [W.weightChainBwd_self, Matrix.one_mul, ← Matrix.rank_transpose,
            Matrix.transpose_mul, transpose_weightChainBwd] at h2
        have hsub := W.rank_fromRows_blocks_le_colBlock Ω k₁ k₂ (Fin.last (L'' + 1))
        rw [hrk_eq, rank_fromRows_mul_left_congr _ _ hL₁ hL₂,
          rank_fromRows_kronecker_one_kronecker, rank_fromRows_mul_self, Matrix.rank_transpose,
          Fintype.card_fin, hBrk,
          ← Matrix.rank_transpose (W.weightChainBwd m (Fin.last (L'' + 1)).castSucc hmlt.le),
          transpose_weightChainBwd, hcrk hmlt.le (Finset.mem_Icc.mpr ⟨le_rfl, hmlt.le⟩),
          gen_kronecker_eq (minFuncDim_le_s _ M Ω.rank) (minFuncDim_le_layer _)] at hsub
        exact hsub
    · obtain ⟨l', hl'⟩ : ∃ l', l.1 = l' + 1 := ⟨l.1 - 1, by omega⟩
      have hl'2 : l' + 2 < L := by have := l.2; omega
      let l₀ : Fin L := ⟨l' + 1, Nat.lt_of_succ_lt hl'2⟩
      obtain rfl : l = l₀ := Fin.ext hl'
      rw [funcColTargetRank_def]; dsimp only
      rw [ite_eq_right_iff.mpr (absurd · hl0), ite_eq_right_iff.mpr (absurd · hll)]
      let k₁ : Fin L := ⟨l', by omega⟩; let k₂ : Fin L := ⟨l' + 2, hl'2⟩
      have hsub : M l₀.castSucc * (W.prefixChain k₁ * Ωᵀ * W.suffixChain l₀).rank +
          M l₀.succ * (W.suffixChainBwd k₂ * Ω * W.prefixChainBwd l₀).rank -
          (W.prefixChain k₁ * Ωᵀ * W.suffixChain l₀).rank *
            (W.suffixChainBwd k₂ * Ω * W.prefixChainBwd l₀).rank ≤
          (W.transFunctionalHessianColBlock Ω l₀).rank := W.le_rank_colBlock_interior Ω hl'2
      have ht_eq : q * M l₀.castSucc + q * M l₀.succ - q ^ 2 =
          M l₀.castSucc * q + M l₀.succ * q - q * q := by rw [Nat.mul_comm q, Nat.mul_comm q, sq]
      rcases lt_trichotomy m l₀.castSucc with hml | hmeq | hlm
      · have hmk₁ : m ≤ k₁.castSucc := by change m.1 ≤ l'; change m.1 < l' + 1 at hml; omega
        rw [htr_rk, hrk_ge_m _ _ hmk₁, hrk_ge_m _ _ hml.le] at hsub
        exact (le_of_eq ht_eq).trans hsub
      · have hqm : M l₀.castSucc = q := by rw [← hmeq, hq]
        rw [hrk_ge_m _ _ hmeq.le] at hsub
        let r₁ := (W.prefixChain k₁ * Ωᵀ * W.suffixChain l₀).rank
        have ht : q * M l₀.castSucc + q * M l₀.succ - q ^ 2 =
            M l₀.castSucc * r₁ + M l₀.succ * q - r₁ * q := by
          rw [hqm, mul_self_add_sub_sq,
            show q * r₁ + M l₀.succ * q = M l₀.succ * q + r₁ * q by ring,
            Nat.add_sub_cancel, Nat.mul_comm]
        exact (le_of_eq ht).trans hsub
      · rcases eq_or_lt_of_le (show l₀.succ ≤ m from hlm) with hmsucc | hlsuccm
        · have hqm : M l₀.succ = q := by rw [hmsucc, hq]
          rw [htr_rk, hrk_le_m _ _ hmsucc.le] at hsub
          let r₂ := (W.suffixChainBwd k₂ * Ω * W.prefixChainBwd l₀).rank
          have ht : q * M l₀.castSucc + q * M l₀.succ - q ^ 2 =
              M l₀.castSucc * q + M l₀.succ * r₂ - q * r₂ := by
            rw [hqm, add_mul_self_sub_sq, Nat.add_sub_cancel, Nat.mul_comm]
          exact (le_of_eq ht).trans hsub
        · rw [htr_rk, hrk_le_m _ _ hlsuccm.le, hrk_le_m _ _ (show k₂.succ ≤ m from hlsuccm)] at hsub
          exact (le_of_eq ht_eq).trans hsub

end DeepLinearNet

/-- **Sharpness counterexample for $L = 3$ under residual-weight alignment**. On architecture
$M = [3, 2, 1, 3]$ with positive-definite input covariance $\Sigma_{xx} = I_3$, there exist a
deep linear network $W$ whose layers and contiguous chains all have maximal rank and a
cross-covariance $\Sigma_{yx}$ with $\Omega = \mathrm{diag}(0, 1, 1)$ ($\mathrm{rank}(\Omega) = 2$,
$q = 1$) such that $W^{3:3} \Omega = 0$ and $\mathrm{rank}(\widehat{H}_f^{\bullet 0}) = 2 \ne 3 =
\mathrm{funcColTargetRank}(3, [3, 2, 1, 3], \mathrm{rank}(\Omega), 0)$. -/
theorem exists_counterexample_funcColRank_alignment :
    let M : Fin 4 → ℕ := ![3, 2, 1, 3]
    ∃ (W : DeepLinearNet 3 M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
      (Syx : Matrix (Fin (M (Fin.last 3))) (Fin (M 0)) ℝ),
      let Ω := W.residualCovariance Sxx Syx
      Sxx.PosDef ∧ (∀ l : Fin 3, (W.weights l).rank = min (M l.succ) (M l.castSucc)) ∧
      (∀ (i j : Fin 4) (hij : i ≤ j), (W.weightChainFwd j i hij).rank =
        (Finset.Icc i j).inf' ⟨i, Finset.left_mem_Icc.mpr hij⟩ M) ∧
      Ω.rank = 2 ∧ minFuncDim 3 M Ω.rank = 1 ∧
      W.weightChainBwd 2 (Fin.last 3) (Fin.le_last 2) * Ω = 0 ∧
      (W.transFunctionalHessianColBlock Ω 0).rank = 2 ∧ funcColTargetRank 3 M Ω.rank 0 = 3 ∧
      (W.transFunctionalHessianColBlock Ω 0).rank ≠ funcColTargetRank 3 M Ω.rank 0 := by
  let M : Fin 4 → ℕ := ![3, 2, 1, 3]
  let W : DeepLinearNet 3 M :=
    { weights := fun l ↦ Matrix.of fun i j ↦ match l with
        | ⟨0, _⟩ => if i.1 = j.1 then 1 else 0
        | ⟨1, _⟩ => if j.1 = 0 then 1 else 0
        | ⟨2, _⟩ => if i.1 = 0 then 1 else 0 }
  let Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ := 1
  let C₀ : Matrix (Fin (M (Fin.last 3))) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ if i.1 = k.1 + 1 then 1 else 0
  let D₀ : Matrix (Fin 2) (Fin (M 0)) ℝ := Matrix.of fun k j ↦ if j.1 = k.1 + 1 then 1 else 0
  let Ω₀ : Matrix (Fin (M (Fin.last 3))) (Fin (M 0)) ℝ := C₀ * D₀
  let Syx : Matrix (Fin (M (Fin.last 3))) (Fin (M 0)) ℝ := W.endToEndMatrix * Sxx - Ω₀
  refine ⟨W, Sxx, Syx, ?_⟩
  have hΩ : W.residualCovariance Sxx Syx = Ω₀ := by
    rw [DeepLinearNet.residualCovariance_def]; simp [Syx]
  have hCD_inv : (C₀ᵀ * C₀) * (D₀ * D₀ᵀ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hC : C₀ᵀ * C₀ = 1 := by
      ext k₁ k₂; rw [Matrix.mul_apply, Finset.sum_eq_single
        ⟨k₁.1 + 1, by have := k₁.2; change k₁.1 + 1 < M (Fin.last 3); simp [M]; omega⟩]
      · simp [C₀, Matrix.one_apply, Fin.ext_iff]
      · intro i _ hi; simp [C₀, Fin.val_ne_of_ne hi]
      · simp
    have hD : D₀ * D₀ᵀ = 1 := by
      ext k₁ k₂; rw [Matrix.mul_apply, Finset.sum_eq_single
        ⟨k₁.1 + 1, by have := k₁.2; change k₁.1 + 1 < M 0; simp [M]; omega⟩]
      · simp [D₀, Matrix.one_apply, Fin.ext_iff]
      · intro j _ hj; simp [D₀, Fin.val_ne_of_ne hj]
      · simp
    rw [hC, hD, Matrix.mul_one]
  have hΩrk : Ω₀.rank = 2 := by
    refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans C₀.rank_le_width) ?_
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((C₀ᵀ * Ω₀) * D₀ᵀ).rank := by
          rw [← hCD_inv]; dsimp only [Ω₀]; simp only [Matrix.mul_assoc]
      _ ≤ Ω₀.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrk_pos : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n),
      A i j ≠ 0 → 1 ≤ A.rank := fun A i j hij ↦ by
    have hs : (A.submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)).rank = 1 :=
      Matrix.rank_of_det_ne_zero (by simpa [Matrix.det_fin_one] using hij)
    simpa [hs] using Matrix.rank_submatrix_le A (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
  have hMpos : ∀ k : Fin 4, 0 < M k := fun k ↦ by fin_cases k <;> decide
  have hwrow0 : ∀ (l : Fin 3) (j : Fin (M l.castSucc)),
      W.weights l ⟨0, hMpos l.succ⟩ j = if j.1 = 0 then 1 else 0 := fun l j ↦ by
    rcases l with ⟨_ | _ | _ | _, hl⟩
    · simp [W, eq_comm]
    · simp [W]
    · have hj : j.1 = 0 := by have := j.2; change j.1 < M 2 at this; simp [M] at this; omega
      simp [W, hj]
    · omega
  have hchain00 : ∀ (b : ℕ) (hb : b < 4) (i : Fin 4) (hij : i ≤ ⟨b, hb⟩),
      W.weightChainFwd ⟨b, hb⟩ i hij ⟨0, hMpos ⟨b, hb⟩⟩ ⟨0, hMpos i⟩ = 1 := by
    intro b; induction b with
    | zero =>
      intro hb i hij; obtain rfl : i = ⟨0, hb⟩ := le_antisymm hij (Fin.zero_le i)
      rw [W.weightChainFwd_self]; rfl
    | succ b ih =>
      intro hb i hij; rcases eq_or_lt_of_le hij with rfl | hlt
      · rw [W.weightChainFwd_self]; rfl
      · let l : Fin 3 := ⟨b, by omega⟩
        have hle : i ≤ l.castSucc := Nat.le_of_lt_succ hlt
        have hih : W.weightChainFwd l.castSucc i hle ⟨0, hMpos l.castSucc⟩ ⟨0, hMpos i⟩ = 1 :=
          ih l.castSucc.2 i hle
        change W.weightChainFwd l.succ i (hle.trans (Fin.castSucc_le_succ l)) _ _ = 1
        rw [W.weightChainFwd_succ_left l hle, Matrix.mul_apply,
          Finset.sum_eq_single ⟨0, hMpos l.castSucc⟩]
        · rw [hwrow0, hih]; simp
        · intro k _ hk; rw [hwrow0]; simp [Fin.val_ne_of_ne hk]
        · simp
  have hrk0 : (W.weights 0).rank = 2 := by
    have hmul : W.weights 0 * (W.weights 0)ᵀ = 1 := by
      ext i₁ i₂; rw [Matrix.mul_apply, Finset.sum_eq_single
        ⟨i₁.1, by have := i₁.2; change i₁.1 < M 1 at this; change i₁.1 < M 0; simp [M] at *; omega⟩]
      · simp [W, Matrix.one_apply, Fin.ext_iff, eq_comm]
      · intro j _ hj; simp [W, (Fin.val_ne_of_ne hj).symm]
      · simp
    refine le_antisymm ((W.weights 0).rank_le_height.trans (by decide)) ?_
    calc 2 = (1 : Matrix (Fin (M 1)) (Fin (M 1)) ℝ).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]; decide
      _ = (W.weights 0 * (W.weights 0)ᵀ).rank := by rw [hmul]
      _ ≤ (W.weights 0).rank := Matrix.rank_mul_le_left _ _
  have hrk1 : (W.weights 1).rank = 1 := le_antisymm ((W.weights 1).rank_le_height.trans (by decide))
    (hrk_pos _ ⟨0, hMpos _⟩ ⟨0, hMpos _⟩ (by rw [hwrow0]; simp))
  have hrk2 : (W.weights 2).rank = 1 := le_antisymm ((W.weights 2).rank_le_width.trans (by decide))
    (hrk_pos _ ⟨0, hMpos _⟩ ⟨0, hMpos _⟩ (by rw [hwrow0]; simp))
  have hchain : ∀ (i j : Fin 4) (hij : i ≤ j),
      (W.weightChainFwd j i hij).rank =
        (Finset.Icc i j).inf' ⟨i, Finset.left_mem_Icc.mpr hij⟩ M := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [W.weightChainFwd_self, Matrix.rank_one, Fintype.card_fin]
      exact le_antisymm (Finset.le_inf' _ _ fun t ht ↦ by
          obtain rfl : t = i := by simpa using ht
          exact le_rfl) (Finset.inf'_le M (Finset.left_mem_Icc.mpr hij))
    · by_cases hi2 : i ≤ 2 ∧ (2 : Fin 4) ≤ j
      · have hle1 : (W.weightChainFwd j i hij).rank ≤ 1 := by
          rw [← W.weightChainFwd_mul hi2.1 hi2.2]
          exact (Matrix.rank_mul_le_left _ _).trans
            ((W.weightChainFwd j 2 hi2.2).rank_le_width.trans (by decide))
        have hge1 : 1 ≤ (W.weightChainFwd j i hij).rank :=
          hrk_pos _ ⟨0, hMpos j⟩ ⟨0, hMpos i⟩ (by rw [hchain00 j.1 j.2 i hij]; exact one_ne_zero)
        have hinf : (Finset.Icc i j).inf' ⟨i, Finset.left_mem_Icc.mpr hij⟩ M = 1 :=
          le_antisymm ((Finset.inf'_le M (Finset.mem_Icc.mpr hi2)).trans (by decide))
            (Finset.le_inf' _ _ fun t _ ↦ hMpos t)
        omega
      · obtain rfl : i = 0 := Fin.ext (by
          change ¬ (i.1 ≤ 2 ∧ 2 ≤ j.1) at hi2; change i.1 < j.1 at hlt; omega)
        obtain rfl : j = 1 := Fin.ext (by
          change ¬ ((0 : Fin 4).1 ≤ 2 ∧ 2 ≤ j.1) at hi2; change 0 < j.1 at hlt; omega)
        have hw0 : W.weightChainFwd 1 0 hij = W.weights 0 := W.weightChainFwd_single 0
        rw [hw0, hrk0]
        refine le_antisymm (Finset.le_inf' _ _ fun t ht ↦ ?_)
          ((Finset.inf'_le M (by decide : (1 : Fin 4) ∈ Finset.Icc 0 1)).trans
            (by change 2 ≤ 2; omega))
        have ht1 : t.1 ≤ 1 := (Finset.mem_Icc.mp ht).2
        rcases t with ⟨_ | _ | t, _⟩
        · change 2 ≤ 3; omega
        · change 2 ≤ 2; omega
        · change t + 2 ≤ 1 at ht1; omega
  have halign : W.weightChainBwd 2 (Fin.last 3) (Fin.le_last 2) * Ω₀ = 0 := by
    have hWC : W.weightChainBwd 2 (Fin.last 3) (Fin.le_last 2) * C₀ = 0 := by
      ext a k; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hw : W.weightChainBwd 2 (Fin.last 3) (Fin.le_last 2) a i = W.weights 2 i a := by
        change W.weightChainBwd (2 : Fin 3).castSucc (2 : Fin 3).succ _ a i = _
        rw [W.weightChainBwd_single]; rfl
      rw [hw]; by_cases hi : i.1 = 0 <;> simp [W, C₀, hi]
    dsimp only [Ω₀]; rw [← Matrix.mul_assoc, hWC, Matrix.zero_mul]
  have hcol : (W.transFunctionalHessianColBlock Ω₀ 0).rank = 2 := by
    have h10 : W.transFunctionalHessianBlock Ω₀ 1 0 = 0 := by
      rw [W.transFunctionalHessianBlock_of_gt Ω₀ (by decide : (0 : Fin 3) < 1)]
      have hs : W.suffixChainBwd 1 * Ω₀ = 0 := halign
      rw [hs, Matrix.zero_mul]; ext ⟨_, _⟩ ⟨_, _⟩; simp
    have h20 : W.transFunctionalHessianBlock Ω₀ 2 0 = Ω₀ ⊗ₖ W.weights 1 := by
      rw [W.transFunctionalHessianBlock_of_gt Ω₀ (by decide : (0 : Fin 3) < 2)]
      change (W.weightChainBwd (Fin.last 3) (Fin.last 3) le_rfl * Ω₀ *
        W.weightChainBwd 0 0 le_rfl) ⊗ₖ W.weightChainFwd (1 : Fin 3).succ (1 : Fin 3).castSucc _ = _
      rw [W.weightChainBwd_self, W.weightChainBwd_self, W.weightChainFwd_single,
        Matrix.one_mul, Matrix.mul_one]
    have hker : LinearMap.ker (W.transFunctionalHessianColBlock Ω₀ 0).mulVecLin =
        LinearMap.ker (W.transFunctionalHessianBlock Ω₀ 2 0).mulVecLin := by
      change LinearMap.ker (blockRows (W.transFunctionalHessianBlock Ω₀ · 0)).mulVecLin = _
      rw [ker_blockRows_mulVecLin]; ext x
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
      refine ⟨fun h ↦ h 2, fun h k ↦ ?_⟩
      fin_cases k
      · simp
      · change W.transFunctionalHessianBlock Ω₀ 1 0 *ᵥ x = 0; rw [h10, zero_mulVec]
      · exact h
    rw [rank_eq_of_ker_mulVecLin_eq hker, h20, Matrix.rank_kronecker, hΩrk, hrk1, Nat.mul_one]
  dsimp only; rw [hΩ]
  have hq : minFuncDim 3 M 2 = 1 := by rw [minFuncDim_def]; decide
  have htgt : funcColTargetRank 3 M 2 0 = 3 := by rw [funcColTargetRank_def]; dsimp; rw [hq]; decide
  refine ⟨Matrix.PosDef.one, fun l ↦ ?_, hchain, hΩrk, by rw [hΩrk]; exact hq, halign, hcol,
    by rw [hΩrk]; exact htgt, by rw [hcol, hΩrk, htgt]; decide⟩
  fin_cases l
  · change (W.weights 0).rank = _; rw [hrk0]; decide
  · change (W.weights 1).rank = _; rw [hrk1]; decide
  · change (W.weights 2).rank = _; rw [hrk2]; decide

/-! ### 4. Overall loss Hessian rank bound, empirical rank gap, and rank deficiency -/

namespace DeepLinearNet

private lemma rank_outerHessian_le {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    let q := Finset.univ.inf' Finset.univ_nonempty M
    (W.outerHessian Sxx).rank ≤ q * (M 0 + M (Fin.last L) - q) := by
  intro q
  let Ao : Matrix (ParamIdx L M) (Fin (M (Fin.last L)) × Fin (M 0)) ℝ :=
    blockRows fun k : Fin L ↦ W.suffixChainBwd k ⊗ₖ W.prefixChain k
  let IdS : Matrix (Fin (M (Fin.last L)) × Fin (M 0)) (Fin (M (Fin.last L)) × Fin (M 0)) ℝ :=
    (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx
  have hfac : W.outerHessian Sxx = Ao * IdS * Aoᵀ := by
    ext ⟨k, ij⟩ ⟨l, pq⟩
    have hblk : ((W.suffixChainBwd k ⊗ₖ W.prefixChain k) * IdS *
        (W.suffixChainBwd l ⊗ₖ W.prefixChain l)ᵀ) ij pq =
        W.outerHessianBlock Sxx k l ij pq := by
      dsimp only [IdS]
      rw [outerHessianBlock_def, Matrix.transpose_kronecker, transpose_suffixChainBwd,
        transpose_prefixChain, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]
    rw [outerHessian_apply, ← hblk]; rfl
  have hle_Ao : (W.outerHessian Sxx).rank ≤ Ao.rank := by
    rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
  have hqm : M m = q := hm.symm
  have hq0 : q ≤ M 0 := Finset.inf'_le M (Finset.mem_univ 0)
  have hqL : q ≤ M (Fin.last L) := Finset.inf'_le M (Finset.mem_univ (Fin.last L))
  have hrhs : q * (M 0 + M (Fin.last L) - q) = q * M (Fin.last L) + q * M 0 - q ^ 2 := by
    obtain ⟨d0, hd0⟩ := le_iff_exists_add.mp hq0
    rw [hd0, Nat.add_assoc q d0, Nat.add_sub_cancel_left,
      show q * M (Fin.last L) + q * (q + d0) = q * (d0 + M (Fin.last L)) + q ^ 2 by ring,
      Nat.add_sub_cancel]
  rw [hrhs]; refine hle_Ao.trans ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hw : Ao.rank ≤ M (Fin.last L) * M 0 := by
      simpa [Fintype.card_prod] using Ao.rank_le_card_width
    exact hw.trans (by rw [hqm, add_mul_self_sub_sq, Nat.mul_comm])
  · by_cases hmL : m = Fin.last L
    · subst hmL
      have hw : Ao.rank ≤ M (Fin.last L) * M 0 := by
        simpa [Fintype.card_prod] using Ao.rank_le_card_width
      exact hw.trans (by rw [hqm, mul_self_add_sub_sq, Nat.mul_comm])
    · let P₁ := (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ
        W.weightChainFwd m 0 (Fin.zero_le m)
      let P₂ := W.weightChainBwd m (Fin.last L) (Fin.le_last m) ⊗ₖ
        (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
      refine (rank_blockRows_le_fromRows _ P₁ P₂ fun k ↦ ?_).trans ?_
      · by_cases hkm : k.succ ≤ m
        · right; right; exact ⟨W.weightChainBwd k.succ m hkm ⊗ₖ W.prefixChain k, by
            dsimp only [P₂]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, suffixChainBwd_def,
              ← W.weightChainBwd_mul hkm (Fin.le_last m)]⟩
        · right; left
          have hmk : m ≤ k.castSucc := by change ¬ k.1 + 1 ≤ m.1 at hkm; change m.1 ≤ k.1; omega
          exact ⟨W.suffixChainBwd k ⊗ₖ W.weightChainFwd k.castSucc m hmk, by
            dsimp only [P₁]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, prefixChain_def,
              ← W.weightChainFwd_mul (Fin.zero_le m) hmk]⟩
      · have hZ := rank_fromRows_one_kronecker_kronecker_one
          (W.weightChainFwd m 0 (Fin.zero_le m))
          (W.weightChainBwd m (Fin.last L) (Fin.le_last m))
        rw [Fintype.card_fin, Fintype.card_fin] at hZ
        exact hZ.le.trans (kronecker_bound_mono
          ((W.weightChainFwd m 0 _).rank_le_height.trans hqm.le)
          ((W.weightChainBwd m _ _).rank_le_height.trans hqm.le) hq0 hqL)

/-- **Overall upper bound on the full loss Hessian rank** ($2 \le L$). -/
theorem rank_lossHessian_le {L : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    let q_o := Finset.univ.inf' Finset.univ_nonempty M
    let q_f := minFuncDim L M Ω.rank
    (W.lossHessian Sxx Ω).rank ≤ (W.outerHessian Sxx).rank + (W.functionalHessian Ω).rank ∧
      (W.lossHessian Sxx Ω).rank ≤
        q_o * (M 0 + M (Fin.last L) - q_o) +
          (2 * q_f * totalHiddenNeurons L M + 2 * q_f * Ω.rank - L * q_f ^ 2) := by
  have hadd : (W.lossHessian Sxx Ω).rank ≤
      (W.outerHessian Sxx).rank + (W.functionalHessian Ω).rank := by
    rw [lossHessian_def]; exact Matrix.rank_add_le _ _
  exact ⟨hadd, hadd.trans (Nat.add_le_add (W.rank_outerHessian_le Sxx)
    (W.rank_functionalHessian_le hL Ω))⟩

private lemma mul_sq_le_two_mul_hidden {L q : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (hM : ∀ i : Fin (L + 1), q ≤ M i) : L * q ^ 2 ≤ 2 * q * totalHiddenNeurons L M := by
  have hhid : (L - 1) * q ≤ totalHiddenNeurons L M := by
    rw [totalHiddenNeurons_def]
    calc (L - 1) * q = ∑ _ : Fin (L - 1), q := by simp
      _ ≤ ∑ l : Fin (L - 1), M ⟨l.1 + 1, by omega⟩ := Finset.sum_le_sum fun _ _ ↦ hM _
  calc L * q ^ 2 ≤ 2 * (L - 1) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) (by omega)
    _ = 2 * q * ((L - 1) * q) := by ring
    _ ≤ 2 * q * totalHiddenNeurons L M := Nat.mul_le_mul_left (2 * q) hhid

/-- **Specialized overall loss Hessian rank upper bound** when
$\min_i M_i \le \mathrm{rank}(\Omega)$ (so $q_f = q_o = q$):
$\mathrm{rank}(H_{\mathcal{L}}) \le 2 q M - L q^2 + 2 q s + q (M_0 + M_L - q)$. -/
theorem rank_lossHessian_le_of_le_rank {L : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (hq : Finset.univ.inf' Finset.univ_nonempty M ≤ Ω.rank) :
    let q := minFuncDim L M Ω.rank
    (W.lossHessian Sxx Ω).rank ≤
      2 * q * totalHiddenNeurons L M - L * q ^ 2 + 2 * q * Ω.rank +
        q * (M 0 + M (Fin.last L) - q) := by
  intro q
  have hqo : Finset.univ.inf' Finset.univ_nonempty M = q := (min_eq_left hq).symm
  have hbd : (W.lossHessian Sxx Ω).rank ≤
      Finset.univ.inf' Finset.univ_nonempty M *
          (M 0 + M (Fin.last L) - Finset.univ.inf' Finset.univ_nonempty M) +
        (2 * q * totalHiddenNeurons L M + 2 * q * Ω.rank - L * q ^ 2) :=
    (W.rank_lossHessian_le hL Sxx Ω).2
  rw [hqo] at hbd
  have hsq : L * q ^ 2 ≤ 2 * q * totalHiddenNeurons L M :=
    mul_sq_le_two_mul_hidden hL (fun i ↦ minFuncDim_le_layer (M := M) (s := Ω.rank) i)
  omega

end DeepLinearNet

/-- Empirical full loss Hessian rank formula $2 q M + q (r + K) - L q^2$. -/
def empiricalLossHessianRank (L : ℕ) (M : Fin (L + 1) → ℕ) (r K q : ℕ) : ℕ :=
  2 * q * totalHiddenNeurons L M + q * (r + K) - L * q ^ 2

/-- Definitional expansion of `empiricalLossHessianRank`. -/
theorem empiricalLossHessianRank_def (L : ℕ) (M : Fin (L + 1) → ℕ) (r K q : ℕ) :
    empiricalLossHessianRank L M r K q =
      2 * q * totalHiddenNeurons L M + q * (r + K) - L * q ^ 2 := by rfl

/-- **Exact additive gap $2 q s - q^2$ between the analytical loss Hessian upper bound and
`empiricalLossHessianRank`**. -/
theorem lossHessianUpperBound_sub_empiricalLossHessianRank {L : ℕ} (hL : 2 ≤ L)
    {M : Fin (L + 1) → ℕ} {r K s q : ℕ} (hM : ∀ i : Fin (L + 1), q ≤ M i)
    (hrK : q ≤ r + K) (hs : q ≤ s) :
    (2 * q * totalHiddenNeurons L M + 2 * q * s - L * q ^ 2 + q * (r + K - q)) -
      empiricalLossHessianRank L M r K q = 2 * q * s - q ^ 2 := by
  have hsq := DeepLinearNet.mul_sq_le_two_mul_hidden hL hM
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp hrK
  obtain ⟨ds, rfl⟩ := le_iff_exists_add.mp hs
  rw [empiricalLossHessianRank_def, hd, Nat.add_sub_cancel_left]
  have h1 : q * (q + d) = q * d + q ^ 2 := by ring
  have h2 : 2 * q * (q + ds) = (2 * q * ds + q ^ 2) + q ^ 2 := by ring
  omega

/-- Specialization of the analytical-vs.-empirical rank gap to the non-bottleneck case $s = q$,
yielding the minimum-dimension-squared gap $q^2$. -/
theorem lossHessianUpperBound_sub_empiricalLossHessianRank_of_eq {L : ℕ} (hL : 2 ≤ L)
    {M : Fin (L + 1) → ℕ} {r K q : ℕ} (hM : ∀ i : Fin (L + 1), q ≤ M i) (hrK : q ≤ r + K) :
    (2 * q * totalHiddenNeurons L M + 2 * q * q - L * q ^ 2 + q * (r + K - q)) -
      empiricalLossHessianRank L M r K q = q ^ 2 := by
  rw [lossHessianUpperBound_sub_empiricalLossHessianRank hL hM hrK le_rfl,
    show 2 * q * q = q ^ 2 + q ^ 2 by ring, Nat.add_sub_cancel]

/-- **Network rank-deficiency identity**: when $r = M_0$ and $K = M_L$, subtracting
`empiricalLossHessianRank` from `totalParams` equals $\sum_{l=0}^{L-1} (M_l - q)(M_{l+1} - q)$,
the parameter count of a network with every layer width reduced by $q$. -/
theorem totalParams_sub_empiricalLossHessianRank {L : ℕ} (hL : 1 ≤ L)
    {M : Fin (L + 1) → ℕ} {q : ℕ} (hM : ∀ i : Fin (L + 1), q ≤ M i) :
    totalParams L M - empiricalLossHessianRank L M (M 0) (M (Fin.last L)) q =
      ∑ l : Fin L, (M l.castSucc - q) * (M l.succ - q) := by
  have hterm : ∀ l : Fin L,
      (M l.castSucc - q) * (M l.succ - q) + (q * M l.castSucc + q * M l.succ) =
        M l.succ * M l.castSucc + q ^ 2 := fun l ↦ by
    obtain ⟨a, ha⟩ := le_iff_exists_add.mp (hM l.castSucc)
    obtain ⟨b, hb⟩ := le_iff_exists_add.mp (hM l.succ)
    rw [ha, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hcast : ∑ l : Fin (L' + 1), M l.castSucc = M 0 + totalHiddenNeurons (L' + 1) M := by
    rw [Fin.sum_univ_succ, totalHiddenNeurons_def]; rfl
  have hsucc : ∑ l : Fin (L' + 1), M l.succ =
      totalHiddenNeurons (L' + 1) M + M (Fin.last (L' + 1)) := by
    rw [Fin.sum_univ_castSucc, totalHiddenNeurons_def]; rfl
  have htot := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦ hterm l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hcast, hsucc, Finset.sum_add_distrib, ← totalParams_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at htot
  have hlin : q * (M 0 + totalHiddenNeurons (L' + 1) M) +
      q * (totalHiddenNeurons (L' + 1) M + M (Fin.last (L' + 1))) =
      2 * q * totalHiddenNeurons (L' + 1) M + q * (M 0 + M (Fin.last (L' + 1))) := by ring
  have hhid : L' * q ≤ totalHiddenNeurons (L' + 1) M := by
    rw [totalHiddenNeurons_def]
    calc L' * q = ∑ _ : Fin L', q := by simp
      _ ≤ ∑ l : Fin L', M ⟨l.1 + 1, by omega⟩ := Finset.sum_le_sum fun _ _ ↦ hM _
  have h1 : 2 * L' * q ^ 2 ≤ 2 * q * totalHiddenNeurons (L' + 1) M := by
    rw [show 2 * L' * q ^ 2 = 2 * q * (L' * q) by ring]; exact Nat.mul_le_mul_left _ hhid
  have h2 : 2 * q ^ 2 ≤ q * (M 0 + M (Fin.last (L' + 1))) := by
    rw [show 2 * q ^ 2 = q * (2 * q) by ring]
    exact Nat.mul_le_mul_left q (by have := hM 0; have := hM (Fin.last (L' + 1)); omega)
  have h3 : (L' + 1) * q ^ 2 ≤ 2 * L' * q ^ 2 + 2 * q ^ 2 := by nlinarith
  rw [hlin] at htot; rw [empiricalLossHessianRank_def]; omega

end Papers.arxiv_2106_16225
