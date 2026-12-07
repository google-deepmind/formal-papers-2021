module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2110_01278.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Scaled ADMM Reductions, `B_k` Consensus Splitting, and Alternating Projection onto `𝒫`

Exact completing-the-square identities, Moreau–Yosida / proximal operator reductions for scaled
ADMM subproblems, block-coordinate subproblem equivalences for the regularized PARAFAC2 objective,
three-way consensus splitting and unique closed-form optimality for the evolving `B_k` updates, and
orthogonal Procrustes plus weighted-centroid monotonic descent for projecting onto `𝒫`.

## Main declarations

* `Papers.arxiv_2110_01278.scaledAugLag_complete_square`,
  `Papers.arxiv_2110_01278.isAdmmXMin_scaled_iff`,
  `Papers.arxiv_2110_01278.isAdmmZMin_scaled_iff`,
  `Papers.arxiv_2110_01278.admmDualUpdate_scaled`,
  `Papers.arxiv_2110_01278.isAdmmZMin_id_scaled_iff_mem_moreauYosidaResolvent`,
  `Papers.arxiv_2110_01278.existsUnique_mem_scaledMoreauYosidaResolvent`,
  `Papers.arxiv_2110_01278.isAdmmZMin_id_scaled_iff_eq_proximalMap` — scaled ADMM augmented
  Lagrangian completing-the-square reduction and proximal resolvent equivalence.
* `Papers.arxiv_2110_01278.regParafac2Obj_isMinOn_B_iff`,
  `Papers.arxiv_2110_01278.regParafac2Obj_isMinOn_A_iff`,
  `Papers.arxiv_2110_01278.regParafac2Obj_isMinOn_d_iff` — AO block-coordinate equivalences for
  `regParafac2Obj` across the `B`, `A`, and `D_k` modes.
* `Papers.arxiv_2110_01278.bSplitObj`,
  `Papers.arxiv_2110_01278.bSplitObj_isMinOn_consensus_iff`,
  `Papers.arxiv_2110_01278.posDef_bNormalMatrix`,
  `Papers.arxiv_2110_01278.isUnit_bNormalMatrix`,
  `Papers.arxiv_2110_01278.bLossUpdate_quad_decomp`,
  `Papers.arxiv_2110_01278.bLossUpdate_isMinOn`,
  `Papers.arxiv_2110_01278.bLossUpdate_isUniqueMin` — three-way consensus splitting equivalence
  and unique global optimality of the closed-form `B_k` update.
* `Papers.arxiv_2110_01278.procrustesStep_mem_stiefelSet`,
  `Papers.arxiv_2110_01278.isCompactSVD_canonicalProcrustes`,
  `Papers.arxiv_2110_01278.procrustesStep_isMinOn_stiefelSet`,
  `Papers.arxiv_2110_01278.orbitDistSq_eq_procrustesStep`,
  `Papers.arxiv_2110_01278.psetApproxDeltaUpdate_quad_decomp`,
  `Papers.arxiv_2110_01278.psetApproxDeltaUpdate_isUniqueMin`,
  `Papers.arxiv_2110_01278.psetApproxIter_mem_and_descent` — orthogonal Procrustes optimality,
  weighted centroid uniqueness, and monotonic descent of alternating constraint projection.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* ``, `` (lines 171–205):
  `regParafac2Obj_isMinOn_B_iff`, `regParafac2Obj_isMinOn_A_iff`, `regParafac2Obj_isMinOn_d_iff`.
* ``, ``, ``,
  ``, `` (lines 208–241, 423–425): `scaledAugLag_complete_square`
  through `isAdmmZMin_id_scaled_iff_eq_proximalMap`.
* ``, ``, ``, ``
  (lines 252–300): `bSplitObj` through `bLossUpdate_isUniqueMin`.
* ``, `` (lines 302–326):
  `procrustesStep_mem_stiefelSet` through `psetApproxIter_mem_and_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Scaled ADMM Augmented Lagrangian and Proximal Reduction -/

/-- Completing-the-square identity rewriting the linear-plus-quadratic augmented Lagrangian
residual penalty in terms of the scaled dual variable `μ` with unscaled multiplier `ρ • μ`. -/
theorem scaledAugLag_complete_square {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ : ℝ) (r μ : H) :
    ⟪ρ • μ, r⟫_ℝ + (ρ / 2) * ‖r‖ ^ 2 = (ρ / 2) * ‖r + μ‖ ^ 2 - (ρ / 2) * ‖μ‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm μ r]; ring

private lemma ereal_add_coe_add (a : EReal) (p c : ℝ) :
    a + ((p + c : ℝ) : EReal) = a + (p : EReal) + (c : EReal) := by
  induction a with
  | bot => simp [EReal.bot_add]
  | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
  | coe r => simp only [← EReal.coe_add, add_assoc]

private lemma ereal_add_coe_le_iff (a b : EReal) (p q c : ℝ) :
    a + ((p + c : ℝ) : EReal) ≤ b + ((q + c : ℝ) : EReal) ↔
      a + (p : EReal) ≤ b + (q : EReal) := by
  rw [ereal_add_coe_add, ereal_add_coe_add]
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  have hsub := add_le_add h (le_rfl : ((-c : ℝ) : EReal) ≤ ((-c : ℝ) : EReal))
  rwa [add_assoc (a + _), ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc (b + _), ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub

/-- Primal `x`-subproblem equivalence between unscaled ADMM with multiplier `ρ • μ` and scaled
ADMM minimizing `x' ↦ f x' + (ρ / 2) * ‖M x' + N y - c + μ‖ ^ 2`. -/
theorem isAdmmXMin_scaled_iff {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (f : H₁ → ℝ) (M : H₁ →L[ℝ] H₃) (N : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ) (y : H₂) (μ : H₃) (x : H₁) :
    ADMM.IsAdmmXMin f M N c ρ y (ρ • μ) x ↔
      IsMinOn (fun x' ↦ f x' + (ρ / 2) * ‖M x' + N y - c + μ‖ ^ 2) Set.univ x := by
  rw [ADMM.isAdmmXMin_iff, isMinOn_univ_iff]
  have hshift : ∀ u : H₁, f u + ⟪ρ • μ, M u⟫_ℝ + (ρ / 2) * ‖M u + N y - c‖ ^ 2 =
      (f u + (ρ / 2) * ‖M u + N y - c + μ‖ ^ 2) - (⟪ρ • μ, N y - c⟫_ℝ + (ρ / 2) * ‖μ‖ ^ 2) := by
    intro u
    have hsq := scaledAugLag_complete_square ρ (M u + N y - c) μ
    have hlin : ⟪ρ • μ, M u + N y - c⟫_ℝ = ⟪ρ • μ, M u⟫_ℝ + ⟪ρ • μ, N y - c⟫_ℝ := by
      rw [show M u + N y - c = M u + (N y - c) by abel, inner_add_right]
    linarith
  refine forall_congr' fun x' ↦ ?_
  rw [hshift x, hshift x']; constructor <;> intro h <;> linarith

/-- Auxiliary `z`-subproblem equivalence between unscaled ADMM with multiplier `ρ • μ` and scaled
ADMM minimizing `y' ↦ g y' + (ρ / 2) * ‖M x + N y' - c + μ‖ ^ 2` in `EReal`. -/
theorem isAdmmZMin_scaled_iff {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (g : H₂ → EReal) (M : H₁ →L[ℝ] H₃) (N : H₂ →L[ℝ] H₃) (c : H₃) (ρ : ℝ) (x : H₁) (μ : H₃)
    (y : H₂) :
    ADMM.IsAdmmZMin g M N c ρ x (ρ • μ) y ↔
      ∀ y', g y + (((ρ / 2) * ‖M x + N y - c + μ‖ ^ 2 : ℝ) : EReal) ≤
        g y' + (((ρ / 2) * ‖M x + N y' - c + μ‖ ^ 2 : ℝ) : EReal) := by
  rw [ADMM.isAdmmZMin_iff]
  have hshift : ∀ u : H₂, ⟪ρ • μ, N u⟫_ℝ + (ρ / 2) * ‖M x + N u - c‖ ^ 2 =
      (ρ / 2) * ‖M x + N u - c + μ‖ ^ 2 + (-(⟪ρ • μ, M x - c⟫_ℝ + (ρ / 2) * ‖μ‖ ^ 2)) := fun u ↦ by
    have hsq := scaledAugLag_complete_square ρ (M x + N u - c) μ
    have hlin : ⟪ρ • μ, M x + N u - c⟫_ℝ = ⟪ρ • μ, N u⟫_ℝ + ⟪ρ • μ, M x - c⟫_ℝ := by
      rw [show M x + N u - c = N u + (M x - c) by abel, inner_add_right]
    linarith
  refine forall_congr' fun y' ↦ ?_
  rw [hshift y, hshift y', ereal_add_coe_le_iff]

/-- Rescaling the ADMM dual multiplier update by `ρ⁻¹` yields `M x + N y - c + μ`. -/
theorem admmDualUpdate_scaled {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (M : H₁ →L[ℝ] H₃) (N : H₂ →L[ℝ] H₃) (c : H₃) {ρ : ℝ} (hρ : ρ ≠ 0) (x : H₁) (y : H₂)
    (μ : H₃) :
    ρ⁻¹ • ADMM.admmDualUpdate M N c ρ x y (ρ • μ) = M x + N y - c + μ := by
  rw [ADMM.admmDualUpdate_def, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul,
    one_smul, add_comm]

/-- When the second linear operator is the identity and `0 < ρ`, the scaled ADMM auxiliary
subproblem reduces to membership in `TauCeti.moreauYosidaResolvent` with step `ρ⁻¹`. -/
theorem isAdmmZMin_id_scaled_iff_mem_moreauYosidaResolvent {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (M : H₁ →L[ℝ] H₂) (c : H₂) {ρ : ℝ} (hρ : 0 < ρ) (x : H₁) (μ y : H₂) :
    ADMM.IsAdmmZMin g M (ContinuousLinearMap.id ℝ H₂) c ρ x (ρ • μ) y ↔
      y ∈ TauCeti.moreauYosidaResolvent g ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (-(M x - c + μ)) := by
  let τ : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hρ)
  change ADMM.IsAdmmZMin g M (ContinuousLinearMap.id ℝ H₂) c ρ x (ρ • μ) y ↔
    y ∈ TauCeti.moreauYosidaResolvent g τ (-(M x - c + μ))
  rw [isAdmmZMin_scaled_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hterm : ∀ w : H₂, ((edist (-(M x - c + μ)) w ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
      (((ρ / 2) * ‖M x + (ContinuousLinearMap.id ℝ H₂) w - c + μ‖ ^ 2 : ℝ) : EReal) := fun w ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ContinuousLinearMap.id_apply]
    congr 1
    rw [show -(M x - c + μ) - w = -(M x + w - c + μ) by abel, norm_neg]
    change ‖M x + w - c + μ‖ ^ 2 / (2 * ρ⁻¹) = (ρ / 2) * ‖M x + w - c + μ‖ ^ 2
    field_simp [hρ.ne']
  refine forall_congr' fun y' ↦ ?_; rw [hterm y, hterm y']

/-- On a complete real Hilbert space, for proper lower semicontinuous `g` with convex real
epigraph and `0 < ρ`, the scaled Moreau–Yosida resolvent with step `ρ⁻¹` has the unique element
`TauCeti.proximalMap`. -/
theorem existsUnique_mem_scaledMoreauYosidaResolvent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_lsc : LowerSemicontinuous g) {ρ : ℝ} (hρ : 0 < ρ) (z : H) :
    (∃! y : H, y ∈ TauCeti.moreauYosidaResolvent g ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ z) ∧
      ∀ y : H, y ∈ TauCeti.moreauYosidaResolvent g ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ z ↔
        y = TauCeti.proximalMap g ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ z := by
  have hτ : (0 : ℝ≥0) < ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ := NNReal.coe_pos.mp (inv_pos.mpr hρ)
  exact ⟨TauCeti.existsUnique_mem_moreauYosidaResolvent hg_proper hg_conv hg_lsc hτ z,
    fun _ ↦ (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_proper hg_conv hg_lsc hτ).symm⟩

/-- On a complete real Hilbert space, when `g` is proper, lower semicontinuous, and has convex
real epigraph and `0 < ρ`, the identity-coupled ADMM `z`-subproblem is uniquely solved by
`TauCeti.proximalMap`. -/
theorem isAdmmZMin_id_scaled_iff_eq_proximalMap {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₂ → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_lsc : LowerSemicontinuous g) (M : H₁ →L[ℝ] H₂) (c : H₂)
    {ρ : ℝ} (hρ : 0 < ρ) (x : H₁) (μ y : H₂) :
    ADMM.IsAdmmZMin g M (ContinuousLinearMap.id ℝ H₂) c ρ x (ρ • μ) y ↔
      y = TauCeti.proximalMap g ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (-(M x - c + μ)) := by
  rw [isAdmmZMin_id_scaled_iff_mem_moreauYosidaResolvent g M c hρ,
    (existsUnique_mem_scaledMoreauYosidaResolvent hg_proper hg_conv hg_lsc hρ _).2]

/-! ### 2. AO Block Subproblems and Three-Way Consensus Splitting for `B_k` -/

/-- Fixing `A` and `d`, minimizing `regParafac2Obj` over `B' ∈ parafac2ConstraintSet J R` is
equivalent to minimizing `∑ k, (‖parafac2Slice A (d k) (B' k) - X k‖ ^ 2 + g_B k (B' k))`. -/
theorem regParafac2Obj_isMinOn_B_iff {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (g_A : Matrix (Fin I) (Fin R) ℝ → ℝ)
    (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (g_D : Fin K → (Fin R → ℝ) → ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) :
    IsMinOn (fun B' ↦ regParafac2Obj X g_A g_B g_D A B' d) (parafac2ConstraintSet J R) B ↔
      IsMinOn (fun B' ↦ ∑ k : Fin K, (‖parafac2Slice A (d k) (B' k) - X k‖ ^ 2 + g_B k (B' k)))
        (parafac2ConstraintSet J R) B := by
  rw [isMinOn_iff, isMinOn_iff]
  have hexp : ∀ B', regParafac2Obj X g_A g_B g_D A B' d =
      (∑ k : Fin K, (‖parafac2Slice A (d k) (B' k) - X k‖ ^ 2 + g_B k (B' k))) +
        (g_A A + ∑ k : Fin K, g_D k (d k)) := fun B' ↦ by
    rw [regParafac2Obj_def, parafac2DataLoss_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  refine forall₂_congr fun B' _ ↦ ?_
  change regParafac2Obj X g_A g_B g_D A B d ≤ regParafac2Obj X g_A g_B g_D A B' d ↔ _
  rw [hexp B, hexp B']; constructor <;> intro h <;> linarith

/-- Fixing `B` and `d`, minimizing `regParafac2Obj` over `A'` is equivalent to minimizing the
`A`-mode subproblem `parafac2DataLoss X A' B d + g_A A'`. -/
theorem regParafac2Obj_isMinOn_A_iff {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (g_A : Matrix (Fin I) (Fin R) ℝ → ℝ)
    (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (g_D : Fin K → (Fin R → ℝ) → ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) :
    IsMinOn (fun A' ↦ regParafac2Obj X g_A g_B g_D A' B d) Set.univ A ↔
      IsMinOn (fun A' ↦ parafac2DataLoss X A' B d + g_A A') Set.univ A := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun A' ↦ ?_
  rw [regParafac2Obj_def, regParafac2Obj_def]; constructor <;> intro h <;> linarith

/-- Fixing `A` and `B`, `d` globally minimizes `regParafac2Obj` if and only if each slice vector
`d k` minimizes `c ↦ ‖parafac2Slice A c (B k) - X k‖ ^ 2 + g_D k c`. -/
theorem regParafac2Obj_isMinOn_d_iff {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (g_A : Matrix (Fin I) (Fin R) ℝ → ℝ)
    (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (g_D : Fin K → (Fin R → ℝ) → ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) :
    IsMinOn (fun d' ↦ regParafac2Obj X g_A g_B g_D A B d') Set.univ d ↔
      ∀ k : Fin K, IsMinOn (fun c ↦ ‖parafac2Slice A c (B k) - X k‖ ^ 2 + g_D k c)
        Set.univ (d k) := by
  classical
  rw [isMinOn_univ_iff]
  have hexp : ∀ d', regParafac2Obj X g_A g_B g_D A B d' =
      (∑ k : Fin K, (‖parafac2Slice A (d' k) (B k) - X k‖ ^ 2 + g_D k (d' k))) +
        (g_A A + ∑ k : Fin K, g_B k (B k)) := fun d' ↦ by
    rw [regParafac2Obj_def, parafac2DataLoss_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  constructor
  · intro hmin k
    rw [isMinOn_univ_iff]; intro c
    let d' : Fin K → Fin R → ℝ := Function.update d k c
    have hle := hmin d'
    rw [hexp d, hexp d'] at hle
    have hsum : (∑ j : Fin K, (‖parafac2Slice A (d' j) (B j) - X j‖ ^ 2 + g_D j (d' j))) -
        (∑ j : Fin K, (‖parafac2Slice A (d j) (B j) - X j‖ ^ 2 + g_D j (d j))) =
        (‖parafac2Slice A c (B k) - X k‖ ^ 2 + g_D k c) -
          (‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 + g_D k (d k)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp [d']
      · intro j _ hjk; simp [d', Function.update_of_ne hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    linarith
  · intro hall d'
    rw [hexp d, hexp d']
    have hsum : ∑ k : Fin K, (‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 + g_D k (d k)) ≤
        ∑ k : Fin K, (‖parafac2Slice A (d' k) (B k) - X k‖ ^ 2 + g_D k (d' k)) :=
      Finset.sum_le_sum fun k _ ↦ isMinOn_univ_iff.mp (hall k) (d' k)
    linarith

/-- Extended-real three-way consensus-split objective coupling slice-wise data fidelity on `B`,
slice-wise regularization on `Z_B`, and the indicator of `parafac2ConstraintSet` on `Y_B`. -/
def bSplitObj {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (B Z_B Y_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) : EReal :=
  ((∑ k : Fin K, (‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 + g_B k (Z_B k)) : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (parafac2ConstraintSet J R) Y_B

/-- Definitional expansion of `bSplitObj`. -/
theorem bSplitObj_def {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (B Z_B Y_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    bSplitObj X A d g_B B Z_B Y_B =
      ((∑ k : Fin K, (‖parafac2Slice A (d k) (B k) - X k‖ ^ 2 + g_B k (Z_B k)) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (parafac2ConstraintSet J R) Y_B := by rfl

/-- Consensus splitting equivalence: `(B, B, B)` minimizes `bSplitObj` on the consensus diagonal
if and only if `B ∈ parafac2ConstraintSet J R` and `B` minimizes the constrained `B`-subproblem. -/
theorem bSplitObj_isMinOn_consensus_iff {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (d : Fin K → Fin R → ℝ) (g_B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    IsMinOn (fun q : ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ×
        ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ×
        ((k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) ↦ bSplitObj X A d g_B q.1 q.2.1 q.2.2)
      {q | (∀ k, q.1 k = q.2.1 k) ∧ (∀ k, q.1 k = q.2.2 k)} (B, B, B) ↔
      B ∈ parafac2ConstraintSet J R ∧
        IsMinOn (fun B' ↦ ∑ k : Fin K, (‖parafac2Slice A (d k) (B' k) - X k‖ ^ 2 + g_B k (B' k)))
          (parafac2ConstraintSet J R) B := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    let Z₀ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ := 0
    have h0_pf2 : Z₀ ∈ parafac2ConstraintSet J R := by
      rw [mem_parafac2ConstraintSet_iff]; intro _ _; simp [Z₀]
    have hB_mem : B ∈ parafac2ConstraintSet J R := by
      by_contra hnot
      have hle : bSplitObj X A d g_B B B B ≤ bSplitObj X A d g_B Z₀ Z₀ Z₀ :=
        hmin (x := (Z₀, Z₀, Z₀)) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [bSplitObj_def, bSplitObj_def, VariationalAnalysis.charIndicator_of_notMem hnot,
        VariationalAnalysis.charIndicator_of_mem h0_pf2, EReal.coe_add_top, add_zero,
        top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨hB_mem, isMinOn_iff.mpr fun B' hB' ↦ ?_⟩
    have hle : bSplitObj X A d g_B B B B ≤ bSplitObj X A d g_B B' B' B' :=
      hmin (x := (B', B', B')) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    simpa only [bSplitObj_def, VariationalAnalysis.charIndicator_of_mem hB_mem,
      VariationalAnalysis.charIndicator_of_mem hB', add_zero, EReal.coe_le_coe_iff] using hle
  · rintro ⟨hB_mem, hmin⟩ ⟨B', Z_B, Y_B⟩ ⟨hZ, hY⟩
    have hZ_eq : Z_B = B' := funext fun k ↦ (hZ k).symm
    have hY_eq : Y_B = B' := funext fun k ↦ (hY k).symm
    change bSplitObj X A d g_B B B B ≤ bSplitObj X A d g_B B' Z_B Y_B
    rw [hZ_eq, hY_eq, bSplitObj_def, bSplitObj_def, VariationalAnalysis.charIndicator_of_mem hB_mem,
      add_zero]
    by_cases hB' : B' ∈ parafac2ConstraintSet J R
    · rw [VariationalAnalysis.charIndicator_of_mem hB', add_zero, EReal.coe_le_coe_iff]
      exact isMinOn_iff.mp hmin B' hB'
    · rw [VariationalAnalysis.charIndicator_of_notMem hB', EReal.coe_add_top]; exact le_top

/-! ### 3. Closed-Form `B_k` Subproblem Optimality -/

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

private lemma frobenius_norm_transpose_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_transpose,
    frobenius_norm_sq_eq_trace_mul_transpose]

private lemma frobenius_inner_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℝ) : ⟪M, N⟫_ℝ = (M * Nᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose (Mᵀ * N),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma norm_add_mul_transpose_sq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m n ℝ) (B Δ : Matrix m r ℝ) (L : Matrix n r ℝ) :
    ‖(B + Δ) * Lᵀ - U‖ ^ 2 = ‖B * Lᵀ - U‖ ^ 2 + 2 * ((B * (Lᵀ * L) - U * L) * Δᵀ).trace +
      (Δ * (Lᵀ * L) * Δᵀ).trace := by
  have hsub : (B + Δ) * Lᵀ - U = (B * Lᵀ - U) + Δ * Lᵀ := by rw [Matrix.add_mul]; abel
  rw [hsub, norm_add_sq_real (B * Lᵀ - U) (Δ * Lᵀ), frobenius_inner_eq_trace_mul_transpose,
    frobenius_norm_sq_eq_trace_mul_transpose (Δ * Lᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc (B * Lᵀ - U), Matrix.sub_mul,
    Matrix.mul_assoc B Lᵀ L, Matrix.mul_assoc Δ Lᵀ (L * Δᵀ), ← Matrix.mul_assoc Lᵀ L Δᵀ,
    ← Matrix.mul_assoc Δ (Lᵀ * L) Δᵀ]

private lemma norm_add_sub_sq_trace {m r : Type*} [Fintype m] [Fintype r]
    (U B Δ : Matrix m r ℝ) :
    ‖B + Δ - U‖ ^ 2 = ‖B - U‖ ^ 2 + 2 * ((B - U) * Δᵀ).trace + (Δ * Δᵀ).trace := by
  rw [show B + Δ - U = (B - U) + Δ by abel, norm_add_sq_real (B - U) Δ,
    frobenius_inner_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose Δ]

private lemma mul_posDef_mul_transpose_diag_eq {m R : ℕ} (H : Matrix (Fin R) (Fin R) ℝ)
    (Δ : Matrix (Fin m) (Fin R) ℝ) (i : Fin m) :
    (Δ * H * Δᵀ) i i = (Δ i) ⬝ᵥ (H *ᵥ (Δ i)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_mul_posDef_mul_transpose_nonneg {m R : ℕ} {H : Matrix (Fin R) (Fin R) ℝ}
    (hH : H.PosDef) (Δ : Matrix (Fin m) (Fin R) ℝ) : 0 ≤ (Δ * H * Δᵀ).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq]
  simpa using hH.posSemidef.dotProduct_mulVec_nonneg (Δ i)

private lemma trace_mul_posDef_mul_transpose_eq_zero_iff {m R : ℕ}
    {H : Matrix (Fin R) (Fin R) ℝ} (hH : H.PosDef) (Δ : Matrix (Fin m) (Fin R) ℝ) :
    (Δ * H * Δᵀ).trace = 0 ↔ Δ = 0 := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  rw [Matrix.trace] at htr
  have hall : ∀ i ∈ Finset.univ, (Δ * H * Δᵀ).diag i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq]
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (Δ i)).mp htr
  ext i r
  have hi : Δ i = 0 := by
    by_contra hne
    have hpos : 0 < star (Δ i) ⬝ᵥ (H *ᵥ (Δ i)) := hH.dotProduct_mulVec_pos hne
    have hzero := hall i (Finset.mem_univ i)
    rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq] at hzero
    simp only [star_trivial] at hpos; linarith
  exact congrFun hi r

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)))

/-- Positive definiteness of `diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • 1` for `0 < ρ_k`. -/
theorem posDef_bNormalMatrix {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    {ρ_k : ℝ} (hρ : 0 < ρ_k) :
    (diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)).PosDef := by
  have hgram : diagonal d_k * Aᵀ * A * diagonal d_k = (A * diagonal d_k)ᴴ * (A * diagonal d_k) := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hgram]
  exact Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_conjTranspose_mul_self (A * diagonal d_k)) (posDef_smul_one hρ)

/-- Nonsingularity (`IsUnit`) of `diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • 1` for `0 < ρ_k`. -/
theorem isUnit_bNormalMatrix {I R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    {ρ_k : ℝ} (hρ : 0 < ρ_k) :
    IsUnit (diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)) := by
  exact (posDef_bNormalMatrix A d_k hρ).isUnit

/-- Exact quadratic decomposition of the `B_k`-subproblem objective around `bLossUpdate`. -/
theorem bLossUpdate_quad_decomp {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) {ρ_k : ℝ} (hρ : 0 < ρ_k)
    (Z_Bk μ_Bk Y_Bk μ_Δk B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    let B_star := bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk
    let H := diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)
    ‖parafac2Slice A d_k B_k - X_k‖ ^ 2 + (ρ_k / 2) * ‖B_k - Z_Bk + μ_Bk‖ ^ 2 +
        (ρ_k / 2) * ‖B_k - Y_Bk + μ_Δk‖ ^ 2 =
      (‖parafac2Slice A d_k B_star - X_k‖ ^ 2 + (ρ_k / 2) * ‖B_star - Z_Bk + μ_Bk‖ ^ 2 +
          (ρ_k / 2) * ‖B_star - Y_Bk + μ_Δk‖ ^ 2) +
        ((B_k - B_star) * H * (B_k - B_star)ᵀ).trace := by
  intro B_star H
  let G : Matrix (Fin I) (Fin R) ℝ := A * diagonal d_k
  let Δ : Matrix (Fin J_k) (Fin R) ℝ := B_k - B_star
  have hB : B_k = B_star + Δ := (add_sub_cancel B_star B_k).symm
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp (isUnit_bNormalMatrix A d_k hρ)
  have hnormal : B_star * H = X_kᵀ * G + (ρ_k / 2) • (Z_Bk - μ_Bk + Y_Bk - μ_Δk) := by
    change bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk * H = _
    rw [bLossUpdate_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul H hdet, Matrix.mul_one,
      Matrix.mul_assoc X_kᵀ A (diagonal d_k)]
  have hGtG : Gᵀ * G = diagonal d_k * Aᵀ * A * diagonal d_k := by
    simp [G, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hslice : ∀ M : Matrix (Fin J_k) (Fin R) ℝ,
      ‖parafac2Slice A d_k M - X_k‖ ^ 2 = ‖M * Gᵀ - X_kᵀ‖ ^ 2 := fun M ↦ by
    rw [parafac2Slice_def, ← frobenius_norm_transpose_sq (G * Mᵀ - X_k), Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hs1 : ‖(B_star + Δ) - Z_Bk + μ_Bk‖ ^ 2 = ‖B_star - Z_Bk + μ_Bk‖ ^ 2 +
      2 * ((B_star - Z_Bk + μ_Bk) * Δᵀ).trace + (Δ * Δᵀ).trace := by
    have h1 : (B_star + Δ) - Z_Bk + μ_Bk = B_star + Δ - (Z_Bk - μ_Bk) := by abel
    have h2 : B_star - (Z_Bk - μ_Bk) = B_star - Z_Bk + μ_Bk := by abel
    rw [h1, norm_add_sub_sq_trace (Z_Bk - μ_Bk) B_star Δ, h2]
  have hs2 : ‖(B_star + Δ) - Y_Bk + μ_Δk‖ ^ 2 = ‖B_star - Y_Bk + μ_Δk‖ ^ 2 +
      2 * ((B_star - Y_Bk + μ_Δk) * Δᵀ).trace + (Δ * Δᵀ).trace := by
    have h1 : (B_star + Δ) - Y_Bk + μ_Δk = B_star + Δ - (Y_Bk - μ_Δk) := by abel
    have h2 : B_star - (Y_Bk - μ_Δk) = B_star - Y_Bk + μ_Δk := by abel
    rw [h1, norm_add_sub_sq_trace (Y_Bk - μ_Δk) B_star Δ, h2]
  rw [hslice B_k, hslice B_star, hB, norm_add_mul_transpose_sq X_kᵀ B_star Δ G, hGtG, hs1, hs2]
  have hquad : (Δ * (diagonal d_k * Aᵀ * A * diagonal d_k) * Δᵀ).trace + ρ_k * (Δ * Δᵀ).trace =
      (Δ * H * Δᵀ).trace := by
    have hsm : ρ_k * (Δ * Δᵀ).trace = (Δ * (ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)) * Δᵀ).trace := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hsm, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
  have hmat : (B_star * (diagonal d_k * Aᵀ * A * diagonal d_k) - X_kᵀ * G) +
      (ρ_k / 2) • (B_star - Z_Bk + μ_Bk) + (ρ_k / 2) • (B_star - Y_Bk + μ_Δk) = 0 := by
    have hBρ : (ρ_k / 2) • B_star + (ρ_k / 2) • B_star =
        B_star * (ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)) := by
      rw [← add_smul, add_halves, Matrix.mul_smul, Matrix.mul_one]
    have hBH : B_star * (diagonal d_k * Aᵀ * A * diagonal d_k) +
        B_star * (ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)) = B_star * H :=
      (Matrix.mul_add B_star _ _).symm
    calc (B_star * (diagonal d_k * Aᵀ * A * diagonal d_k) - X_kᵀ * G) +
          (ρ_k / 2) • (B_star - Z_Bk + μ_Bk) + (ρ_k / 2) • (B_star - Y_Bk + μ_Δk)
        = (B_star * (diagonal d_k * Aᵀ * A * diagonal d_k) +
            ((ρ_k / 2) • B_star + (ρ_k / 2) • B_star)) -
            (X_kᵀ * G + (ρ_k / 2) • (Z_Bk - μ_Bk + Y_Bk - μ_Δk)) := by
          simp only [smul_add, smul_sub]; abel
      _ = B_star * H - (X_kᵀ * G + (ρ_k / 2) • (Z_Bk - μ_Bk + Y_Bk - μ_Δk)) := by rw [hBρ, hBH]
      _ = 0 := sub_eq_zero.mpr hnormal
  have htr0 : (((B_star * (diagonal d_k * Aᵀ * A * diagonal d_k) - X_kᵀ * G) +
      (ρ_k / 2) • (B_star - Z_Bk + μ_Bk) + (ρ_k / 2) • (B_star - Y_Bk + μ_Δk)) * Δᵀ).trace = 0 := by
    rw [hmat, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr0
  rw [add_sub_cancel_left]
  linarith [hquad, htr0]

/-- Global optimality of `bLossUpdate` for the `B_k` subproblem when `0 < ρ_k`. -/
theorem bLossUpdate_isMinOn {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) {ρ_k : ℝ} (hρ : 0 < ρ_k)
    (Z_Bk μ_Bk Y_Bk μ_Δk : Matrix (Fin J_k) (Fin R) ℝ) :
    IsMinOn (fun B_k ↦ ‖parafac2Slice A d_k B_k - X_k‖ ^ 2 +
        (ρ_k / 2) * ‖B_k - Z_Bk + μ_Bk‖ ^ 2 + (ρ_k / 2) * ‖B_k - Y_Bk + μ_Δk‖ ^ 2)
      Set.univ (bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk) := by
  rw [isMinOn_univ_iff]; intro B_k
  rw [bLossUpdate_quad_decomp X_k A d_k hρ Z_Bk μ_Bk Y_Bk μ_Δk B_k]
  linarith [trace_mul_posDef_mul_transpose_nonneg (posDef_bNormalMatrix A d_k hρ)
    (B_k - bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk)]

/-- Exact unique global minimizer characterization of `bLossUpdate` when `0 < ρ_k`. -/
theorem bLossUpdate_isUniqueMin {I J_k R : ℕ} (X_k : Matrix (Fin I) (Fin J_k) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ) {ρ_k : ℝ} (hρ : 0 < ρ_k)
    (Z_Bk μ_Bk Y_Bk μ_Δk B_k : Matrix (Fin J_k) (Fin R) ℝ) :
    IsMinOn (fun B' ↦ ‖parafac2Slice A d_k B' - X_k‖ ^ 2 +
        (ρ_k / 2) * ‖B' - Z_Bk + μ_Bk‖ ^ 2 + (ρ_k / 2) * ‖B' - Y_Bk + μ_Δk‖ ^ 2)
      Set.univ B_k ↔ B_k = bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk := by
  set B_star := bLossUpdate X_k A d_k ρ_k Z_Bk μ_Bk Y_Bk μ_Δk
  have hH := posDef_bNormalMatrix A d_k hρ
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ bLossUpdate_isMinOn X_k A d_k hρ Z_Bk μ_Bk Y_Bk μ_Δk⟩
  have hle := isMinOn_univ_iff.mp hmin B_star
  rw [bLossUpdate_quad_decomp X_k A d_k hρ Z_Bk μ_Bk Y_Bk μ_Δk B_k] at hle
  have hnonneg := trace_mul_posDef_mul_transpose_nonneg hH (B_k - B_star)
  have hzero : ((B_k - B_star) *
      (diagonal d_k * Aᵀ * A * diagonal d_k + ρ_k • (1 : Matrix (Fin R) (Fin R) ℝ)) *
      (B_k - B_star)ᵀ).trace = 0 := by linarith
  exact sub_eq_zero.mp ((trace_mul_posDef_mul_transpose_eq_zero_iff hH (B_k - B_star)).mp hzero)

/-! ### 4. Orthogonal Procrustes, Weighted Centroid, and Alternating Projection -/

/-- For any compact SVD `D` of a `J_k × R` matrix of inner rank `R`, `procrustesStep D` belongs
to `stiefelSet J_k R`. -/
theorem procrustesStep_mem_stiefelSet {J_k R : ℕ} {D : CompactSVD J_k R R}
    {M : Matrix (Fin J_k) (Fin R) ℝ} (hD : D.IsCompactSVD M) :
    procrustesStep D ∈ stiefelSet J_k R := by
  obtain ⟨hU, hV, -, -⟩ := (CompactSVD.isCompactSVD_iff D M).mp hD
  rw [mem_stiefelSet_iff, procrustesStep_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᵀ, hU, Matrix.one_mul, mul_eq_one_comm.mp hV]

/-- Whenever `R ≤ J_k`, reindexing `Matrix.canonicalThinSVD (W * Δ_Bᵀ)` along `min J_k R = R`
yields a canonical compact SVD of `W * Δ_Bᵀ`. -/
theorem isCompactSVD_canonicalProcrustes {J_k R : ℕ} (hRJ : R ≤ J_k)
    (W : Matrix (Fin J_k) (Fin R) ℝ) (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    ((Matrix.canonicalThinSVD (W * Δ_Bᵀ)).castRank (Nat.min_eq_right hRJ)).IsCompactSVD
      (W * Δ_Bᵀ) := by
  exact ((CompactSVD.isOrderedThinSVD_iff _ _).mp
    (Matrix.isOrderedThinSVD_canonicalThinSVD (W * Δ_Bᵀ))).1.castRank (Nat.min_eq_right hRJ)

/-- Orthogonal Procrustes optimality: given any compact SVD `D` of `W * Δ_Bᵀ`, `procrustesStep D`
globally minimizes `P ↦ ‖W - P * Δ_B‖ ^ 2` over `stiefelSet J_k R`. -/
theorem procrustesStep_isMinOn_stiefelSet {J_k R : ℕ} (W : Matrix (Fin J_k) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) {D : CompactSVD J_k R R}
    (hD : D.IsCompactSVD (W * Δ_Bᵀ)) :
    IsMinOn (fun P ↦ ‖W - P * Δ_B‖ ^ 2) (stiefelSet J_k R) (procrustesStep D) := by
  intro P hP
  obtain ⟨hU, hV, hs, hM⟩ := (CompactSVD.isCompactSVD_iff D (W * Δ_Bᵀ)).mp hD
  have hP_orth : Pᵀ * P = 1 := mem_stiefelSet_iff.mp hP
  have hPs_orth : (procrustesStep D)ᵀ * procrustesStep D = 1 :=
    mem_stiefelSet_iff.mp (procrustesStep_mem_stiefelSet hD)
  have hexpand : ∀ Q : Matrix (Fin J_k) (Fin R) ℝ, Qᵀ * Q = 1 →
      ‖W - Q * Δ_B‖ ^ 2 = ‖W‖ ^ 2 + ‖Δ_B‖ ^ 2 - 2 * (Qᵀ * (W * Δ_Bᵀ)).trace := fun Q hQ ↦ by
    rw [norm_sub_sq_real, real_inner_comm (Q * Δ_B) W,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.trace_mul_comm Δ_Bᵀ (Qᵀ * W), Matrix.mul_assoc,
      frobenius_norm_sq_eq_trace_transpose_mul (Q * Δ_B), Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← frobenius_norm_sq_eq_trace_transpose_mul Δ_B]
    ring
  change ‖W - procrustesStep D * Δ_B‖ ^ 2 ≤ ‖W - P * Δ_B‖ ^ 2
  rw [hexpand (procrustesStep D) hPs_orth, hexpand P hP_orth]
  suffices htr : (Pᵀ * (W * Δ_Bᵀ)).trace ≤ ((procrustesStep D)ᵀ * (W * Δ_Bᵀ)).trace by linarith
  rw [hM, CompactSVD.eval_def]
  have htr_star : ((procrustesStep D)ᵀ * (D.U * diagonal D.s * D.Vᵀ)).trace = ∑ r, D.s r := by
    rw [procrustesStep_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (D.V * D.Uᵀ * (D.U * diagonal D.s * D.Vᵀ)).trace
        = (D.V * ((D.Uᵀ * D.U) * diagonal D.s) * D.Vᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (D.Vᵀ * (D.V * diagonal D.s)).trace := by rw [hU, Matrix.one_mul, Matrix.trace_mul_comm]
      _ = ∑ r : Fin R, D.s r := by
          rw [← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_P : (Pᵀ * (D.U * diagonal D.s * D.Vᵀ)).trace =
      ∑ r : Fin R, (D.Uᵀ * (P * D.V)) r r * D.s r := by
    calc (Pᵀ * (D.U * diagonal D.s * D.Vᵀ)).trace
        = (((D.Vᵀ * Pᵀ * D.U) * diagonal D.s)).trace := by
          rw [← Matrix.mul_assoc Pᵀ (D.U * diagonal D.s) D.Vᵀ, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ∑ r : Fin R, (D.Uᵀ * (P * D.V)) r r * D.s r := by
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have ht : (D.Uᵀ * (P * D.V))ᵀ = D.Vᵀ * Pᵀ * D.U := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [Matrix.diag_apply, Matrix.mul_diagonal, ← ht, Matrix.transpose_apply]
  rw [htr_star, htr_P]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_left (hs r) ?_
  set W_P : Matrix (Fin J_k) (Fin R) ℝ := P * D.V
  have hWP_orth : W_Pᵀ * W_P = 1 := by
    dsimp only [W_P]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hP_orth, Matrix.one_mul,
      hV]
  have hUrr : ∑ j : Fin J_k, D.U j r ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun hU r) r
  have hWPrr : ∑ j : Fin J_k, W_P j r ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun hWP_orth r) r
  have hsq_nonneg : 0 ≤ ∑ j : Fin J_k, (D.U j r - W_P j r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_expand : ∑ j : Fin J_k, (D.U j r - W_P j r) ^ 2 =
      (∑ j : Fin J_k, D.U j r ^ 2) - 2 * (D.Uᵀ * W_P) r r + ∑ j : Fin J_k, W_P j r ^ 2 := by
    have hsub : ∀ j : Fin J_k, (D.U j r - W_P j r) ^ 2 =
        D.U j r ^ 2 + (-2 * (D.U j r * W_P j r)) + W_P j r ^ 2 := fun _ ↦ by ring
    simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; ring
  linarith

/-- Given a compact SVD `D` of `W * Δ_Bᵀ`, `orbitDistSq W Δ_B` equals
`‖W - procrustesStep D * Δ_B‖ ^ 2`. -/
theorem orbitDistSq_eq_procrustesStep {J_k R : ℕ} (W : Matrix (Fin J_k) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) {D : CompactSVD J_k R R}
    (hD : D.IsCompactSVD (W * Δ_Bᵀ)) :
    orbitDistSq W Δ_B = ‖W - procrustesStep D * Δ_B‖ ^ 2 := by
  rw [orbitDistSq_def]
  exact IsLeast.csInf_eq ⟨⟨procrustesStep D, procrustesStep_mem_stiefelSet hD, rfl⟩,
    by rintro _ ⟨P, hP, rfl⟩; exact procrustesStep_isMinOn_stiefelSet W Δ_B hD hP⟩

/-- Exact quadratic decomposition of the weighted blueprint objective around
`psetApproxDeltaUpdate` when all `P k` lie in `stiefelSet (J k) R` and `0 < ∑ k, ρ k`. -/
theorem psetApproxDeltaUpdate_quad_decomp {K R : ℕ} {J : Fin K → ℕ}
    {ρ : Fin K → ℝ} (hρ : 0 < ∑ k : Fin K, ρ k)
    {P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ} (hP : ∀ k : Fin K, P k ∈ stiefelSet (J k) R)
    (B μ_Δ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (Δ : Matrix (Fin R) (Fin R) ℝ) :
    let Δ_star := psetApproxDeltaUpdate ρ P B μ_Δ
    ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ‖ ^ 2 =
      (∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ_star‖ ^ 2) +
        ((∑ k : Fin K, ρ k) / 2) * ‖Δ - Δ_star‖ ^ 2 := by
  intro Δ_star
  set E : Matrix (Fin R) (Fin R) ℝ := Δ - Δ_star
  have hΔ : Δ = Δ_star + E := (add_sub_cancel Δ_star Δ).symm
  have hterm : ∀ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ‖ ^ 2 =
      (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ_star‖ ^ 2 +
        ⟪E, -(ρ k • ((P k)ᵀ * (B k + μ_Δ k) - Δ_star))⟫_ℝ + (ρ k / 2) * ‖E‖ ^ 2 := fun k ↦ by
    have hPk : (P k)ᵀ * P k = 1 := mem_stiefelSet_iff.mp (hP k)
    have hsub : B k + μ_Δ k - P k * Δ = (B k + μ_Δ k - P k * Δ_star) - P k * E := by
      rw [hΔ, Matrix.mul_add]; abel
    have hnormE : ‖P k * E‖ ^ 2 = ‖E‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul (P k * E), Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (P k)ᵀ (P k), hPk, Matrix.one_mul,
        ← frobenius_norm_sq_eq_trace_transpose_mul E]
    have hinner : ⟪B k + μ_Δ k - P k * Δ_star, P k * E⟫_ℝ =
        ⟪E, (P k)ᵀ * (B k + μ_Δ k) - Δ_star⟫_ℝ := by
      rw [real_inner_comm (P k * E), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.mul_assoc Eᵀ (P k)ᵀ, Matrix.mul_sub,
        ← Matrix.mul_assoc (P k)ᵀ (P k), hPk, Matrix.one_mul]
    have hsmul : ⟪E, ρ k • ((P k)ᵀ * (B k + μ_Δ k) - Δ_star)⟫_ℝ =
        ρ k * ⟪E, (P k)ᵀ * (B k + μ_Δ k) - Δ_star⟫_ℝ := by
      rw [frobenius_inner_eq_trace_mul_transpose, frobenius_inner_eq_trace_mul_transpose,
        Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hsub, norm_sub_sq_real, hnormE, hinner, inner_neg_right, hsmul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← inner_sum, ← Finset.sum_mul, ← Finset.sum_div]
  have hsum_zero : ∑ k : Fin K, -(ρ k • ((P k)ᵀ * (B k + μ_Δ k) - Δ_star)) = 0 := by
    simp_rw [smul_sub, neg_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hΔ_sum : (∑ k : Fin K, ρ k) • Δ_star = ∑ k : Fin K, ρ k • ((P k)ᵀ * (B k + μ_Δ k)) := by
      change (∑ k : Fin K, ρ k) • psetApproxDeltaUpdate ρ P B μ_Δ = _
      rw [psetApproxDeltaUpdate_def, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [hΔ_sum, sub_self]
  rw [hsum_zero, inner_zero_right, add_zero]

/-- Unique global optimality of `psetApproxDeltaUpdate` when all `P k ∈ stiefelSet (J k) R` and
`0 < ∑ k, ρ k`. -/
theorem psetApproxDeltaUpdate_isUniqueMin {K R : ℕ} {J : Fin K → ℕ}
    {ρ : Fin K → ℝ} (hρ : 0 < ∑ k : Fin K, ρ k)
    {P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ} (hP : ∀ k : Fin K, P k ∈ stiefelSet (J k) R)
    (B μ_Δ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (Δ : Matrix (Fin R) (Fin R) ℝ) :
    IsMinOn (fun Δ' ↦ ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ'‖ ^ 2) Set.univ Δ ↔
      Δ = psetApproxDeltaUpdate ρ P B μ_Δ := by
  set Δ_star := psetApproxDeltaUpdate ρ P B μ_Δ
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin Δ_star
    rw [psetApproxDeltaUpdate_quad_decomp hρ hP B μ_Δ Δ] at hle
    have hnorm_zero : ‖Δ - Δ_star‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    rw [frobenius_norm_sq_eq_trace_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hnorm_zero
    exact sub_eq_zero.mp hnorm_zero
  · rintro rfl Δ'
    rw [psetApproxDeltaUpdate_quad_decomp hρ hP B μ_Δ Δ']
    linarith [show 0 ≤ ((∑ k : Fin K, ρ k) / 2) * ‖Δ' - Δ_star‖ ^ 2 by positivity]

/-- One alternating iteration of slice-wise `procrustesStep` followed by `psetApproxDeltaUpdate`
produces `(P', Δ') ∈ kiersParamSet J R` with `kiersParamMap (P', Δ') ∈ parafac2ConstraintSet J R`
and monotonically decreases the weighted projection objective. -/
theorem psetApproxIter_mem_and_descent {K R : ℕ} {J : Fin K → ℕ}
    {ρ : Fin K → ℝ} (hρ_nonneg : ∀ k : Fin K, 0 ≤ ρ k) (hρ_pos : 0 < ∑ k : Fin K, ρ k)
    {P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ} (hP : ∀ k : Fin K, P k ∈ stiefelSet (J k) R)
    (B μ_Δ : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) (Δ : Matrix (Fin R) (Fin R) ℝ)
    {D : (k : Fin K) → CompactSVD (J k) R R}
    (hD : ∀ k : Fin K, (D k).IsCompactSVD ((B k + μ_Δ k) * Δᵀ)) :
    let P' : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ := fun k ↦ procrustesStep (D k)
    let Δ' : Matrix (Fin R) (Fin R) ℝ := psetApproxDeltaUpdate ρ P' B μ_Δ
    (P', Δ') ∈ kiersParamSet J R ∧ kiersParamMap (P', Δ') ∈ parafac2ConstraintSet J R ∧
      ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P' k * Δ'‖ ^ 2 ≤
        ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ‖ ^ 2 := by
  intro P' Δ'
  have hP' : ∀ k : Fin K, P' k ∈ stiefelSet (J k) R := fun k ↦ procrustesStep_mem_stiefelSet (hD k)
  have hmem_kiers : (P', Δ') ∈ kiersParamSet J R :=
    mem_kiersParamSet_iff.mpr fun k ↦ mem_stiefelSet_iff.mp (hP' k)
  have hmem_pf2 : kiersParamMap (P', Δ') ∈ parafac2ConstraintSet J R := by
    rw [mem_parafac2ConstraintSet_iff]; intro k₁ k₂
    have hgram : ∀ k : Fin K, (kiersParamMap (P', Δ') k)ᵀ * kiersParamMap (P', Δ') k =
        Δ'ᵀ * Δ' := fun k ↦ by
      rw [kiersParamMap_apply, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (P' k)ᵀ (P' k), mem_stiefelSet_iff.mp (hP' k), Matrix.one_mul]
    rw [hgram k₁, hgram k₂]
  have hstep1 : ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P' k * Δ‖ ^ 2 ≤
      ∑ k : Fin K, (ρ k / 2) * ‖B k + μ_Δ k - P k * Δ‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (procrustesStep_isMinOn_stiefelSet (B k + μ_Δ k) Δ (hD k) (hP k))
      (div_nonneg (hρ_nonneg k) zero_le_two)
  have hstep2 := ((psetApproxDeltaUpdate_isUniqueMin hρ_pos hP' B μ_Δ Δ').mpr rfl) (Set.mem_univ Δ)
  exact ⟨hmem_kiers, hmem_pf2, hstep2.trans hstep1⟩

end

end Papers.arxiv_2110_01278
