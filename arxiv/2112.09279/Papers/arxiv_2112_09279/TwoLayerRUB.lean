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

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2112_09279.Defs
public import Papers.arxiv_2112_09279.LossBounds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2112_09279.ConjugateLemmas

/-!
# Two-Layer Robust Upper Bounds via Convex–Concave Conjugate Duality

Formalizes the two-layer ReLU adversarial margin decomposition, `L_p`–`L_q` conjugate reduction,
first-order linear approximation recovery, closed-form `L_1` robust upper bound, and empirical
cross-entropy robust training objective of `arXiv:2112.09279v2` (Section 5) under standard Lean
axioms.

## Main declarations

* `twoLayerP`, `twoLayerQ`, `theorem1_twoLayer_decomposition_ereal`,
  `theorem1_twoLayer_decomposition`, `theorem1_twoLayer_decomposition_le`.
* `corollary1DualObj`, `corollary1_twoLayer_lp`, `twoLayer_linear_approx_recovery`,
  `differentiableAt_twoLayer_of_preActivation_ne_zero`,
  `networkJacobian_twoLayer_transpose_mulVec`, `twoLayer_linear_approx_eq_arubMarginApprox`.
* `twoLayerG1`, `twoLayerG2`, `sSup_corollary1DualObj_unitBox`, `theorem2_twoLayer_l1_ub`,
  `theorem2_twoLayer_l1_ub_of_mem_unitBox`, `twoLayer_certified_class_of_rub_neg`,
  `twoLayerRubSampleLoss`, `twoLayerRubEmpiricalLoss`,
  `sSup_crossEntropyLoss_le_twoLayerRubSampleLoss`,
  `robustEmpiricalLoss_le_twoLayerRubEmpiricalLoss`.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Section 5
(`sec:RUB`, lines 376–491, Theorem `general-decomposition1`, Corollary `cor:p-norm1`,
Eq. `linear-approx-vals`, Theorem `last`, and Eq. `eq:upper-bound`).

## Formalization Notes

Theorem 1 (`\label{general-decomposition1}`, `arXiv:2112.09279v2`, Section 5, lines 378–420)
applies Lemma 2 along the affine first-layer pre-activation map
`δ ↦ z^1(θ, x + δ) = W^1 (x + δ) + b^1`, so exact equality holds whenever `U` is nonempty and
convex (`theorem1_twoLayer_decomposition_ereal`, `theorem1_twoLayer_decomposition`), while `≤`
holds unconditionally (`theorem1_twoLayer_decomposition_le`). In Corollary 1, `lpBall p ρ` with
`p.HolderConjugate q` and `0 ≤ ρ` satisfies `1 ≤ p`,
hence is automatically nonempty, convex, and bounded (`corollary1_twoLayer_lp`); see
`README.md#formalization-notes` Item 1.
-/

public section

namespace Papers.arxiv_2112_09279

open scoped ENNReal NNReal
open Matrix

/-! ### Internal order, boundedness, and calculus helpers -/

private theorem ereal_add_coe_cancel (a : EReal) (c : ℝ) :
    a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  | top => simp

private theorem ereal_add_neg_coe_cancel (a : EReal) (c : ℝ) :
    a + ((-c : ℝ) : EReal) + (c : EReal) = a := by
  simpa only [neg_neg] using ereal_add_coe_cancel a (-c)

private theorem ereal_biSup_add_coe {α : Type*} (S : Set α) (f : α → EReal) (c : ℝ) :
    (⨆ a ∈ S, (f a + (c : EReal))) = (⨆ a ∈ S, f a) + (c : EReal) := by
  refine le_antisymm (iSup₂_le fun a ha ↦
    add_le_add_left (le_iSup₂ (f := fun a (_ : a ∈ S) ↦ f a) a ha) _) ?_
  have hle : (⨆ a ∈ S, f a) ≤ (⨆ a ∈ S, (f a + (c : EReal))) + ((-c : ℝ) : EReal) :=
    iSup₂_le fun a ha ↦ by
      rw [← ereal_add_coe_cancel (f a) c]
      exact add_le_add_left (le_iSup₂ (f := fun a (_ : a ∈ S) ↦ f a + (c : EReal)) a ha) _
  have hle' := add_le_add_left hle (c : EReal)
  rwa [ereal_add_neg_coe_cancel] at hle'

private theorem ereal_biInf_add_coe {α : Type*} (S : Set α) (f : α → EReal) (c : ℝ) :
    (⨅ a ∈ S, (f a + (c : EReal))) = (⨅ a ∈ S, f a) + (c : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun a ha ↦
    add_le_add_left (iInf₂_le (f := fun a (_ : a ∈ S) ↦ f a) a ha) _)
  have hle : (⨅ a ∈ S, (f a + (c : EReal))) + ((-c : ℝ) : EReal) ≤ ⨅ a ∈ S, f a :=
    le_iInf₂ fun a ha ↦ by
      rw [← ereal_add_coe_cancel (f a) c]
      exact add_le_add_left (iInf₂_le (f := fun a (_ : a ∈ S) ↦ f a + (c : EReal)) a ha) _
  have hle' := add_le_add_left hle (c : EReal)
  rwa [ereal_add_neg_coe_cancel] at hle'

private theorem csSup_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' S)) (c : ℝ) : sSup ((fun a ↦ f a + c) '' S) = sSup (f '' S) + c := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_add : BddAbove ((fun a ↦ f a + c) '' S) :=
    ⟨B + c, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (hB ⟨a, ha, rfl⟩) c⟩
  refine le_antisymm (csSup_le (hS.image _) (by
      rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (le_csSup ⟨B, hB⟩ ⟨a, ha, rfl⟩) c)) ?_
  suffices sSup (f '' S) ≤ sSup ((fun a ↦ f a + c) '' S) - c by linarith
  refine csSup_le (hS.image _) ?_; rintro _ ⟨a, ha, rfl⟩; linarith [le_csSup hbdd_add ⟨a, ha, rfl⟩]

private theorem csInf_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hbdd : BddBelow (f '' S)) (c : ℝ) : sInf ((fun a ↦ f a + c) '' S) = sInf (f '' S) + c := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_add : BddBelow ((fun a ↦ f a + c) '' S) :=
    ⟨B + c, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (hB ⟨a, ha, rfl⟩) c⟩
  refine le_antisymm ?_ (le_csInf (hS.image _) (by
      rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (csInf_le ⟨B, hB⟩ ⟨a, ha, rfl⟩) c))
  suffices sInf ((fun a ↦ f a + c) '' S) - c ≤ sInf (f '' S) by linarith
  refine le_csInf (hS.image _) ?_; rintro _ ⟨a, ha, rfl⟩; linarith [csInf_le hbdd_add ⟨a, ha, rfl⟩]

private theorem abs_dotProduct_le_sum_abs_mul_norm {ι : Type*} [Fintype ι] (u z : ι → ℝ) :
    |dotProduct u z| ≤ (∑ i : ι, |u i|) * ‖z‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) (abs_nonneg _)

private theorem convex_image_preActivation_zero (r : Fin 3 → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) {U : Set (Fin (r 0) → ℝ)}
    (hU_conv : Convex ℝ U) : Convex ℝ ((fun δ ↦ preActivation r θ (x + δ) 0) '' U) := by
  rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩ a b ha hb hab
  refine ⟨a • δ₁ + b • δ₂, hU_conv hδ₁ hδ₂ ha hb hab, ?_⟩
  have hx : x + (a • δ₁ + b • δ₂) = a • (x + δ₁) + b • (x + δ₂) := by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination x m * hab.symm
  dsimp only; rw [preActivation_zero, preActivation_zero, preActivation_zero, hx, mulVec_add,
    mulVec_smul, mulVec_smul]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (θ 0).2 j * hab.symm

private theorem isBounded_image_preActivation_zero (r : Fin 3 → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) {U : Set (Fin (r 0) → ℝ)}
    (hU_bdd : Bornology.IsBounded U) :
    Bornology.IsBounded ((fun δ ↦ preActivation r θ (x + δ) 0) '' U) := by
  rw [isBounded_iff_forall_norm_le] at hU_bdd ⊢
  obtain ⟨C, hC⟩ := hU_bdd
  let Wsum : ℝ := ∑ j : Fin (r 1), ∑ m : Fin (r 0), |(θ 0).1 j m|
  have hM_nn : 0 ≤ Wsum * (‖x‖ + max C 0) + ‖(θ 0).2‖ :=
    add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (add_nonneg (norm_nonneg x) (le_max_right C 0))) (norm_nonneg _)
  refine ⟨Wsum * (‖x‖ + max C 0) + ‖(θ 0).2‖, ?_⟩; rintro _ ⟨δ, hδ, rfl⟩
  rw [pi_norm_le_iff_of_nonneg hM_nn]; intro (j : Fin (r 1))
  dsimp only; rw [preActivation_zero, Pi.add_apply, Real.norm_eq_abs, mulVec]
  have hsum_le : ∑ m : Fin (r 0), |(θ 0).1 j m| ≤ Wsum :=
    Finset.single_le_sum (f := fun j' : Fin (r 1) ↦ ∑ m : Fin (r 0), |(θ 0).1 j' m|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h1 := (abs_dotProduct_le_sum_abs_mul_norm ((θ 0).1 j) (x + δ)).trans <|
    mul_le_mul hsum_le
      ((norm_add_le x δ).trans (add_le_add_right ((hC δ hδ).trans (le_max_left C 0)) ‖x‖))
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h2 : |(θ 0).2 j| ≤ ‖(θ 0).2‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ 0).2 j
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem csSup_image_max {α : Type*} {S : Set α} (hS : S.Nonempty) {f₁ f₂ : α → ℝ}
    (hb₁ : BddAbove (f₁ '' S)) (hb₂ : BddAbove (f₂ '' S)) :
    BddAbove ((fun a ↦ max (f₁ a) (f₂ a)) '' S) ∧
      sSup ((fun a ↦ max (f₁ a) (f₂ a)) '' S) = max (sSup (f₁ '' S)) (sSup (f₂ '' S)) := by
  obtain ⟨B₁, hB₁⟩ := hb₁; obtain ⟨B₂, hB₂⟩ := hb₂
  have hbdd : BddAbove ((fun a ↦ max (f₁ a) (f₂ a)) '' S) :=
    ⟨max B₁ B₂, by rintro _ ⟨a, ha, rfl⟩; exact max_le_max (hB₁ ⟨a, ha, rfl⟩) (hB₂ ⟨a, ha, rfl⟩)⟩
  refine ⟨hbdd, le_antisymm (csSup_le (hS.image _) (by
      rintro _ ⟨a, ha, rfl⟩
      exact max_le_max (le_csSup ⟨B₁, hB₁⟩ ⟨a, ha, rfl⟩) (le_csSup ⟨B₂, hB₂⟩ ⟨a, ha, rfl⟩)))
    (max_le (csSup_le (hS.image _) (by
        rintro _ ⟨a, ha, rfl⟩; exact (le_max_left _ _).trans (le_csSup hbdd ⟨a, ha, rfl⟩)))
      (csSup_le (hS.image _) (by
        rintro _ ⟨a, ha, rfl⟩; exact (le_max_right _ _).trans (le_csSup hbdd ⟨a, ha, rfl⟩))))⟩

private theorem csSup_image_sup' {α β : Type*} {S : Set α} (hS : S.Nonempty) {I : Finset β}
    (hI : I.Nonempty) {F : β → α → ℝ} (hbdd : ∀ m ∈ I, BddAbove ((F m) '' S)) :
    BddAbove ((fun a ↦ I.sup' hI (fun m ↦ F m a)) '' S) ∧
      sSup ((fun a ↦ I.sup' hI (fun m ↦ F m a)) '' S) = I.sup' hI (fun m ↦ sSup ((F m) '' S)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton m =>
    simp only [Finset.sup'_singleton]; exact ⟨hbdd m (Finset.mem_singleton_self m), trivial⟩
  | cons m J hm hJ ih =>
    obtain ⟨hbdd_J, heq_J⟩ := ih fun m' hm' ↦ hbdd m' (Finset.mem_cons_of_mem hm')
    obtain ⟨hbdd_max, heq_max⟩ := csSup_image_max hS (hbdd m (Finset.mem_cons_self m J)) hbdd_J
    have hfun : (fun a ↦ (Finset.cons m J hm).sup' (Finset.cons_nonempty hm) (fun m' ↦ F m' a)) =
        fun a ↦ max (F m a) (J.sup' hJ (fun m' ↦ F m' a)) := funext fun _ ↦ Finset.sup'_cons hJ _
    rw [hfun, Finset.sup'_cons hJ, ← heq_J]; exact ⟨hbdd_max, heq_max⟩

private theorem hasFDerivAt_relu_of_ne_zero {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    HasFDerivAt (fun u : ℝ ↦ max u 0)
      (max (Real.sign u₀) 0 • ContinuousLinearMap.id ℝ ℝ) u₀ := by
  rcases lt_trichotomy u₀ 0 with hneg | rfl | hpos
  · have hsign : max (Real.sign u₀) 0 = 0 := by rw [Real.sign_of_neg hneg]; norm_num
    rw [hsign, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) u₀).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun u hu ↦ max_eq_right (le_of_lt hu))
  · exact (hu₀ rfl).elim
  · have hsign : max (Real.sign u₀) 0 = 1 := by
      rw [Real.sign_of_pos hpos]; exact max_eq_left zero_le_one
    rw [hsign, one_smul]
    exact (hasFDerivAt_id u₀).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun u hu ↦ max_eq_left (le_of_lt hu))

private noncomputable def rowMulVecCLM {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, W i j • ContinuousLinearMap.proj j

private theorem rowMulVecCLM_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (v : Fin n → ℝ) : rowMulVecCLM W i v = (W *ᵥ v) i := by simp [rowMulVecCLM, mulVec, dotProduct]

private theorem hasFDerivAt_twoLayer_coord (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    {x : Fin (r 0) → ℝ} (hz : ∀ j : Fin (r 1), preActivation r θ x 0 j ≠ 0)
    (k : Fin (r (Fin.last 2))) :
    HasFDerivAt (fun x' ↦ networkOutput r θ x' k)
      ((rowMulVecCLM (θ 1).1 k).comp (ContinuousLinearMap.pi fun j : Fin (r 1) ↦
        signGate (preActivation r θ x 0) j • rowMulVecCLM (θ 0).1 j)) x := by
  have hrelu (j : Fin (r 1)) :
      HasFDerivAt (fun x' ↦ reluVec (preActivation r θ x' 0) j)
        (signGate (preActivation r θ x 0) j • rowMulVecCLM (θ 0).1 j) x := by
    have hpre : HasFDerivAt (fun x' ↦ preActivation r θ x' 0 j) (rowMulVecCLM (θ 0).1 j) x := by
      have heq : (fun x' ↦ preActivation r θ x' 0 j) =
          fun x' ↦ rowMulVecCLM (θ 0).1 j x' + (θ 0).2 j := by
        ext x'; rw [preActivation_zero, Pi.add_apply, rowMulVecCLM_apply]
      rw [heq]; exact (rowMulVecCLM (θ 0).1 j).hasFDerivAt.add_const ((θ 0).2 j)
    have hlin : (max (Real.sign (preActivation r θ x 0 j)) 0 •
        ContinuousLinearMap.id ℝ ℝ).comp (rowMulVecCLM (θ 0).1 j) =
        signGate (preActivation r θ x 0) j • rowMulVecCLM (θ 0).1 j := by
      ext v; simp [signGate_apply]
    simpa [Function.comp_def, reluVec_apply, hlin] using
      (hasFDerivAt_relu_of_ne_zero (hz j)).comp x hpre
  have hout : (fun x' ↦ networkOutput r θ x' k) =
      fun x' ↦ rowMulVecCLM (θ 1).1 k (reluVec (preActivation r θ x' 0)) + (θ 1).2 k := by
    ext x'; rw [networkOutput_two, Pi.add_apply, rowMulVecCLM_apply]
  rw [hout]
  exact ((rowMulVecCLM (θ 1).1 k).hasFDerivAt.comp x (hasFDerivAt_pi.mpr hrelu)).add_const _

/-! ### Dual weight vectors and two-layer convex–concave saddle decomposition -/

/-- Positive-part dual weight vector `p(s) = [(W^2)ᵀ c_k]^+ ⊙ s` on the hidden layer. -/
def twoLayerP (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (y k : Fin (r (Fin.last 2)))
    (s : Fin (r 1) → ℝ) : Fin (r 1) → ℝ :=
  hadamard (reluVec (((θ 1).1).transpose *ᵥ classContrast y k)) s

/-- Vector-level definition of `twoLayerP`. -/
theorem twoLayerP_def (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (s : Fin (r 1) → ℝ) :
    twoLayerP r θ y k s =
      hadamard (reluVec (((θ 1).1).transpose *ᵥ classContrast y k)) s := by rfl

/-- Coordinatewise evaluation of `twoLayerP`. -/
@[simp, grind =]
theorem twoLayerP_apply (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (s : Fin (r 1) → ℝ) (j : Fin (r 1)) :
    twoLayerP r θ y k s j = max ((((θ 1).1).transpose *ᵥ classContrast y k) j) 0 * s j := by
  rw [twoLayerP_def, hadamard_apply, reluVec_apply]

/-- At the true class `k = y`, `twoLayerP` vanishes identically. -/
@[simp]
theorem twoLayerP_self (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y : Fin (r (Fin.last 2))) (s : Fin (r 1) → ℝ) : twoLayerP r θ y y s = 0 := by ext j; simp

/-- Negative-part dual weight vector `q(t) = [-(W^2)ᵀ c_k]^+ ⊙ t` on the hidden layer. -/
def twoLayerQ (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (y k : Fin (r (Fin.last 2)))
    (t : Fin (r 1) → ℝ) : Fin (r 1) → ℝ :=
  hadamard (reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))) t

/-- Vector-level definition of `twoLayerQ`. -/
theorem twoLayerQ_def (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) :
    twoLayerQ r θ y k t =
      hadamard (reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))) t := by rfl

/-- Coordinatewise evaluation of `twoLayerQ`. -/
@[simp, grind =]
theorem twoLayerQ_apply (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) (j : Fin (r 1)) :
    twoLayerQ r θ y k t j = max (-(((θ 1).1).transpose *ᵥ classContrast y k) j) 0 * t j := by
  rw [twoLayerQ_def, hadamard_apply, reluVec_apply, Pi.neg_apply]

/-- At the true class `k = y`, `twoLayerQ` vanishes identically. -/
@[simp]
theorem twoLayerQ_self (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) : twoLayerQ r θ y y t = 0 := by ext j; simp

/-- Extended-real two-layer adversarial class-margin saddle decomposition over any nonempty convex
uncertainty set `U`. -/
theorem theorem1_twoLayer_decomposition_ereal (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) :
    (⨆ δ ∈ U, ((dotProduct (classContrast y k) (networkOutput r θ (x + δ)) : ℝ) : EReal)) =
      ⨆ s ∈ unitBox (Fin (r 1)), ⨅ t ∈ unitBox (Fin (r 1)), ⨆ δ ∈ U,
        ((dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (preActivation r θ (x + δ) 0) +
          dotProduct (classContrast y k) (θ 1).2 : ℝ) : EReal) := by
  let wPos : Fin (r 1) → ℝ := reluVec (((θ 1).1).transpose *ᵥ classContrast y k)
  let wNeg : Fin (r 1) → ℝ := reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))
  let z : (Fin (r 0) → ℝ) → (Fin (r 1) → ℝ) := fun δ ↦ preActivation r θ (x + δ) 0
  let c₀ : ℝ := dotProduct (classContrast y k) (θ 1).2
  have hlhs : (⨆ δ ∈ U,
      ((dotProduct (classContrast y k) (networkOutput r θ (x + δ)) : ℝ) : EReal)) =
      (⨆ δ ∈ U,
        ((dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ)) : ℝ) : EReal)) +
        (c₀ : EReal) := by
    rw [← ereal_biSup_add_coe]; refine iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
    rw [← EReal.coe_add, networkOutput_two, dotProduct_add, dotProduct_mulVec_reluVec_decomp]
  have hrhs : (⨆ s ∈ unitBox (Fin (r 1)), ⨅ t ∈ unitBox (Fin (r 1)), ⨆ δ ∈ U,
      ((dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (z δ) + c₀ : ℝ) : EReal)) =
      (⨆ s ∈ unitBox (Fin (r 1)), ⨅ t ∈ unitBox (Fin (r 1)), ⨆ δ ∈ U,
        ((dotProduct (hadamard wPos s - hadamard wNeg t) (z δ) : ℝ) : EReal)) + (c₀ : EReal) := by
    rw [← ereal_biSup_add_coe]; refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
    rw [← ereal_biInf_add_coe]; refine iInf_congr fun t ↦ iInf_congr fun _ ↦ ?_
    rw [← ereal_biSup_add_coe]; refine iSup_congr fun δ ↦ iSup_congr fun _ ↦ ?_
    rw [← EReal.coe_add, twoLayerP_def, twoLayerQ_def]
  rw [hlhs, hrhs]; congr 1
  exact ereal_iSup_reluDiff_eq_unitBox_of_convex
    (fun j ↦ reluVec_nonneg _ j) (fun j ↦ reluVec_nonneg _ j) hU_ne
    (convex_image_preActivation_zero r θ x hU_conv)

private theorem sSup_twoLayer_sides_shift (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) :
    let wPos : Fin (r 1) → ℝ := reluVec (((θ 1).1).transpose *ᵥ classContrast y k)
    let wNeg : Fin (r 1) → ℝ := reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))
    let z : (Fin (r 0) → ℝ) → (Fin (r 1) → ℝ) := fun δ ↦ preActivation r θ (x + δ) 0
    let c₀ : ℝ := dotProduct (classContrast y k) (θ 1).2
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' U) =
      sSup ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) +
        c₀ ∧
    sSup ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (z δ) + c₀) '' U)) ''
          unitBox (Fin (r 1)))) '' unitBox (Fin (r 1))) =
      sSup ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
        dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox (Fin (r 1)))) '' unitBox (Fin (r 1))) + c₀ := by
  intro wPos wNeg z c₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_preActivation_zero r θ x hU_bdd)
  let R : ℝ := max C 0
  have hz_norm : ∀ δ ∈ U, ‖z δ‖ ≤ R := fun δ hδ ↦ (hC (z δ) ⟨δ, hδ, rfl⟩).trans (le_max_left C 0)
  let B : ℝ := (∑ j : Fin (r 1), (|wPos j| + |wNeg j|)) * R
  have hB_dot : ∀ (u v : Fin (r 1) → ℝ),
      (∀ j, |u j| ≤ |wPos j| + |wNeg j|) → ‖v‖ ≤ R → |dotProduct u v| ≤ B := fun u v hu hv ↦
    (abs_dotProduct_le_sum_abs_mul_norm u v).trans (mul_le_mul (Finset.sum_le_sum fun j _ ↦ hu j)
      hv (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hB_lhs : BddAbove
      ((fun δ ↦ dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) '' U) := by
    refine ⟨B, ?_⟩; rintro _ ⟨δ, hδ, rfl⟩
    have hrelu_R : ‖reluVec (z δ)‖ ≤ R := by
      rw [pi_norm_le_iff_of_nonneg (le_max_right C 0)]
      intro j; rw [Real.norm_eq_abs, abs_of_nonneg (reluVec_nonneg _ j), reluVec_apply]
      have hzj : |z δ j| ≤ R :=
        (show |z δ j| ≤ ‖z δ‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z δ) j).trans
          (hz_norm δ hδ)
      exact max_le ((le_abs_self _).trans hzj) (le_max_right C 0)
    dsimp only; rw [← sub_dotProduct]
    exact (le_abs_self _).trans (hB_dot _ _ (fun j ↦ abs_sub _ _) hrelu_R)
  have hψ_abs (s) (hs : s ∈ unitBox (Fin (r 1))) (t) (ht : t ∈ unitBox (Fin (r 1))) (δ)
      (hδ : δ ∈ U) : |dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)| ≤ B := by
    rw [mem_unitBox_iff] at hs ht
    refine hB_dot _ _ (fun j ↦ ?_) (hz_norm δ hδ)
    rw [Pi.sub_apply, hadamard_apply, hadamard_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hs j).1, abs_of_nonneg (ht j).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hs j).2)
      (mul_le_of_le_one_right (abs_nonneg _) (ht j).2)
  have hF_bdd (s) (hs : s ∈ unitBox (Fin (r 1))) (t) (ht : t ∈ unitBox (Fin (r 1))) :
      BddAbove ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U) :=
    ⟨B, by rintro _ ⟨δ, hδ, rfl⟩; exact (le_abs_self _).trans (hψ_abs s hs t ht δ hδ)⟩
  have ⟨δ₀, hδ₀⟩ := hU_ne
  have hG_bddBelow (s) (hs : s ∈ unitBox (Fin (r 1))) : BddBelow ((fun t ↦
      sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
        unitBox (Fin (r 1))) :=
    ⟨-B, by
      rintro _ ⟨t, ht, rfl⟩
      exact (neg_le_of_abs_le (hψ_abs s hs t ht δ₀ hδ₀)).trans
        (le_csSup (hF_bdd s hs t ht) ⟨δ₀, hδ₀, rfl⟩)⟩
  have hH_bddAbove : BddAbove ((fun s ↦ sInf ((fun t ↦
      sSup ((fun δ ↦ dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
        unitBox (Fin (r 1)))) '' unitBox (Fin (r 1))) :=
    ⟨B, by
      rintro _ ⟨s, hs, rfl⟩
      exact (csInf_le (hG_bddBelow s hs) ⟨0, zero_mem_unitBox _, rfl⟩).trans
        (csSup_le (hU_ne.image _) (by
          rintro _ ⟨δ, hδ, rfl⟩
          exact (le_abs_self _).trans (hψ_abs s hs 0 (zero_mem_unitBox _) δ hδ)))⟩
  have hlhs_fun : (fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) =
      fun δ ↦ (dotProduct wPos (reluVec (z δ)) - dotProduct wNeg (reluVec (z δ))) + c₀ :=
    funext fun δ ↦ by rw [networkOutput_two, dotProduct_add, dotProduct_mulVec_reluVec_decomp]
  refine ⟨by rw [hlhs_fun, csSup_image_add_const hU_ne hB_lhs c₀], ?_⟩
  have houter : ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
      dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (z δ) + c₀) '' U)) ''
        unitBox (Fin (r 1)))) '' unitBox (Fin (r 1))) =
      ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
        dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U)) ''
          unitBox (Fin (r 1))) + c₀) '' unitBox (Fin (r 1))) := by
    refine Set.image_congr fun s hs ↦ ?_
    have hmid : ((fun t ↦ sSup ((fun δ ↦
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (z δ) + c₀) '' U)) ''
          unitBox (Fin (r 1))) =
        ((fun t ↦ sSup ((fun δ ↦
          dotProduct (hadamard wPos s - hadamard wNeg t) (z δ)) '' U) + c₀) ''
            unitBox (Fin (r 1))) :=
      Set.image_congr fun t ht ↦ by
        rw [twoLayerP_def, twoLayerQ_def]; exact csSup_image_add_const hU_ne (hF_bdd s hs t ht) c₀
    rw [hmid]; exact csInf_image_add_const (nonempty_unitBox (Fin (r 1))) (hG_bddBelow s hs) c₀
  rw [houter]; exact csSup_image_add_const (nonempty_unitBox (Fin (r 1))) hH_bddAbove c₀

/-- Real `sSup`/`sInf` two-layer adversarial class-margin saddle decomposition over any nonempty,
convex, bounded uncertainty set `U`. -/
theorem theorem1_twoLayer_decomposition (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' U) =
      sSup ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (preActivation r θ (x + δ) 0) +
          dotProduct (classContrast y k) (θ 1).2) '' U)) '' unitBox (Fin (r 1)))) ''
            unitBox (Fin (r 1))) := by
  obtain ⟨hlhs, hrhs⟩ := sSup_twoLayer_sides_shift r θ x y k hU_ne hU_bdd
  rw [hlhs, hrhs]; congr 1
  exact sSup_reluDiff_eq_unitBox_of_convex
    (fun j ↦ reluVec_nonneg _ j) (fun j ↦ reluVec_nonneg _ j) hU_ne
    (convex_image_preActivation_zero r θ x hU_conv)
    (isBounded_image_preActivation_zero r θ x hU_bdd)

/-- Unconditional real `sSup`/`sInf` two-layer adversarial class-margin saddle upper bound over any
nonempty bounded uncertainty set `U` (without requiring convexity of `U`). -/
theorem theorem1_twoLayer_decomposition_le (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {U : Set (Fin (r 0) → ℝ)}
    (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' U) ≤
      sSup ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (preActivation r θ (x + δ) 0) +
          dotProduct (classContrast y k) (θ 1).2) '' U)) '' unitBox (Fin (r 1)))) ''
            unitBox (Fin (r 1))) := by
  obtain ⟨hlhs, hrhs⟩ := sSup_twoLayer_sides_shift r θ x y k hU_ne hU_bdd
  rw [hlhs, hrhs]
  exact add_le_add_left (sSup_reluDiff_le_unitBox
    (fun j ↦ reluVec_nonneg _ j) (fun j ↦ reluVec_nonneg _ j) hU_ne
    (isBounded_image_preActivation_zero r θ x hU_bdd)) _

/-! ### `L_p`–`L_q` conjugate reduction and first-order linear approximation recovery -/

/-- Inner dual-norm saddle objective
`ρ ‖(W^1)ᵀ (p(s) - q(t))‖_q + (p(s) - q(t))ᵀ (W^1 x + b^1) + c_kᵀ b^2`. -/
noncomputable def corollary1DualObj (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (q : ℝ≥0∞) (ρ : ℝ) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2)))
    (s t : Fin (r 1) → ℝ) : ℝ :=
  ρ * lpNorm q (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t)) +
    dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) ((θ 0).1 *ᵥ x + (θ 0).2) +
    dotProduct (classContrast y k) (θ 1).2

/-- Unapplied definition of `corollary1DualObj`. -/
theorem corollary1DualObj_def (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (q : ℝ≥0∞)
    (ρ : ℝ) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) (s : Fin (r 1) → ℝ) :
    corollary1DualObj r θ q ρ x y k s = fun t ↦
      ρ * lpNorm q (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t)) +
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) ((θ 0).1 *ᵥ x + (θ 0).2) +
        dotProduct (classContrast y k) (θ 1).2 := by rfl

/-- Pointwise evaluation of `corollary1DualObj`. -/
@[grind =]
theorem corollary1DualObj_apply (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (q : ℝ≥0∞)
    (ρ : ℝ) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) (s t : Fin (r 1) → ℝ) :
    corollary1DualObj r θ q ρ x y k s t =
      ρ * lpNorm q (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t)) +
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) ((θ 0).1 *ᵥ x + (θ 0).2) +
        dotProduct (classContrast y k) (θ 1).2 := by rfl

/-- At the true class `k = y`, `corollary1DualObj` vanishes identically. -/
@[simp]
theorem corollary1DualObj_self (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (q : ℝ≥0∞)
    (ρ : ℝ) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2))) (s t : Fin (r 1) → ℝ) :
    corollary1DualObj r θ q ρ x y y s t = 0 := by simp [corollary1DualObj_apply]

/-- Exact `L_p`–`L_q` dual-norm saddle representation of the worst-case two-layer class margin over
`lpBall p ρ` for Hölder-conjugate exponents `p, q` and `0 ≤ ρ`. -/
theorem corollary1_twoLayer_lp (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall p ρ) =
      sSup ((fun s ↦ sInf ((fun t ↦
        ρ * lpNorm q (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t)) +
          dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) ((θ 0).1 *ᵥ x + (θ 0).2) +
          dotProduct (classContrast y k) (θ 1).2) '' unitBox (Fin (r 1)))) ''
            unitBox (Fin (r 1))) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [theorem1_twoLayer_decomposition r θ x y k (nonempty_lpBall p hρ) (convex_lpBall hp1 ρ)
    (isBounded_lpBall hp1 ρ)]
  congr 1; refine Set.image_congr fun s _ ↦ ?_; congr 1; refine Set.image_congr fun t _ ↦ ?_
  let v : Fin (r 1) → ℝ := twoLayerP r θ y k s - twoLayerQ r θ y k t
  have hlin : (fun δ : Fin (r 0) → ℝ ↦
      dotProduct v (preActivation r θ (x + δ) 0) + dotProduct (classContrast y k) (θ 1).2) =
      fun δ ↦ (dotProduct v ((θ 0).1 *ᵥ x + (θ 0).2) + dotProduct (classContrast y k) (θ 1).2) +
        dotProduct (((θ 0).1).transpose *ᵥ v) δ := by
    ext δ; rw [preActivation_zero, mulVec_add]
    have hδ : dotProduct v ((θ 0).1 *ᵥ δ) = dotProduct (((θ 0).1).transpose *ᵥ v) δ := by
      rw [dotProduct_mulVec, mulVec_transpose]
    simp only [dotProduct_add]; rw [hδ]; ring
  dsimp only; rw [hlin, sSup_add_dotProduct_lpBall hpq hρ]; ring

/-- Evaluating `corollary1DualObj` at `s = t = signGate (preActivation r θ x 0)` recovers the
nominal margin plus the first-order dual-norm penalty. -/
theorem twoLayer_linear_approx_recovery (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (q : ℝ≥0∞) (ρ : ℝ) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) :
    corollary1DualObj r θ q ρ x y k
        (signGate (preActivation r θ x 0)) (signGate (preActivation r θ x 0)) =
      ρ * lpNorm q (((θ 0).1).transpose *ᵥ
          hadamard (((θ 1).1).transpose *ᵥ classContrast y k)
            (signGate (preActivation r θ x 0))) +
        dotProduct (classContrast y k) (networkOutput r θ x) := by
  let g₀ : Fin (r 1) → ℝ := signGate (preActivation r θ x 0)
  let w : Fin (r 1) → ℝ := ((θ 1).1).transpose *ᵥ classContrast y k
  have hpq_diff : twoLayerP r θ y k g₀ - twoLayerQ r θ y k g₀ = hadamard w g₀ := by
    calc twoLayerP r θ y k g₀ - twoLayerQ r θ y k g₀
        = hadamard (reluVec w - reluVec (-w)) g₀ := by
            ext j; simp only [twoLayerP_def, twoLayerQ_def, Pi.sub_apply, hadamard_apply]; ring
      _ = hadamard w g₀ := by rw [reluVec_sub_reluVec_neg]
  have hnom : dotProduct (hadamard w g₀) ((θ 0).1 *ᵥ x + (θ 0).2) +
      dotProduct (classContrast y k) (θ 1).2 =
      dotProduct (classContrast y k) (networkOutput r θ x) := by
    rw [← preActivation_zero r θ x, dotProduct_hadamard_comm, hadamard_comm,
      hadamard_signGate_eq_reluVec]
    have htr : dotProduct w (reluVec (preActivation r θ x 0)) =
        dotProduct (classContrast y k) ((θ 1).1 *ᵥ reluVec (preActivation r θ x 0)) := by
      symm; dsimp only [w]; rw [dotProduct_mulVec, mulVec_transpose]
    rw [htr, ← dotProduct_add, ← networkOutput_two]
  rw [corollary1DualObj_apply, hpq_diff, add_assoc, hnom]

/-- Whenever every hidden pre-activation coordinate `z^1(θ, x)_j` is nonzero, `networkOutput r θ`
is genuinely Fréchet-differentiable at `x`. -/
theorem differentiableAt_twoLayer_of_preActivation_ne_zero (r : Fin 3 → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hz : ∀ j : Fin (r 1), preActivation r θ x 0 j ≠ 0) :
    DifferentiableAt ℝ (networkOutput r θ) x :=
  differentiableAt_pi.mpr fun k ↦ (hasFDerivAt_twoLayer_coord r θ hz k).differentiableAt

/-- Explicit transpose-Jacobian formula `(∇_x z^2(θ, x))ᵀ c` on the interior of a linear
activation region (`∀ j, z^1(θ, x)_j ≠ 0`). -/
theorem networkJacobian_twoLayer_transpose_mulVec (r : Fin 3 → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hz : ∀ j : Fin (r 1), preActivation r θ x 0 j ≠ 0) (c : Fin (r (Fin.last 2)) → ℝ) :
    (networkJacobian r θ x).transpose *ᵥ c =
      ((θ 0).1).transpose *ᵥ
        hadamard (((θ 1).1).transpose *ᵥ c) (signGate (preActivation r θ x 0)) := by
  ext m
  have hjac (κ : Fin (r (Fin.last 2))) : networkJacobian r θ x κ m =
      ∑ j : Fin (r 1), (θ 1).1 κ j * (signGate (preActivation r θ x 0) j * (θ 0).1 j m) := by
    rw [networkJacobian_apply, (hasFDerivAt_twoLayer_coord r θ hz κ).fderiv,
      ContinuousLinearMap.comp_apply, rowMulVecCLM_apply, mulVec, dotProduct]
    simp only [ContinuousLinearMap.pi_apply, smul_apply, smul_eq_mul, rowMulVecCLM_apply,
      mulVec_single_one, Matrix.col_apply]; rfl
  simp only [mulVec, dotProduct, transpose_apply, hadamard_apply, hjac, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun κ _ ↦ by ring

/-- When `∀ j, preActivation r θ x 0 j ≠ 0`, substituting `s = t = signGate (preActivation r θ x 0)`
into `corollary1DualObj` coincides with `arubMarginApprox` on `networkJacobian r θ x`. -/
theorem twoLayer_linear_approx_eq_arubMarginApprox (r : Fin 3 → ℕ)
    (θ : (reluMLPSpec r).Parameters) (q : ℝ≥0∞) (ρ : ℝ) {x : Fin (r 0) → ℝ}
    (hz : ∀ j : Fin (r 1), preActivation r θ x 0 j ≠ 0) (y k : Fin (r (Fin.last 2))) :
    corollary1DualObj r θ q ρ x y k
        (signGate (preActivation r θ x 0)) (signGate (preActivation r θ x 0)) =
      arubMarginApprox q ρ y (networkOutput r θ x) (networkJacobian r θ x) k := by
  rw [twoLayer_linear_approx_recovery, arubMarginApprox_apply,
    networkJacobian_twoLayer_transpose_mulVec r θ hz (classContrast y k), add_comm]

/-! ### Closed-form `L_1` robust upper bound and empirical cross-entropy RUB -/

/-- Auxiliary first-layer coordinate-perturbed pre-activation vector
`g^1_m(θ, a) = a W^1 e_m + (W^1 x + b^1)`. -/
def twoLayerG1 (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (m : Fin (r 0)) (a : ℝ) : Fin (r 1) → ℝ :=
  a • ((θ 0).1 *ᵥ Pi.single m 1) + ((θ 0).1 *ᵥ x + (θ 0).2)

/-- Vector-level definition of `twoLayerG1`. -/
theorem twoLayerG1_def (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (m : Fin (r 0)) (a : ℝ) :
    twoLayerG1 r θ x m a =
      a • ((θ 0).1 *ᵥ Pi.single m 1) + ((θ 0).1 *ᵥ x + (θ 0).2) := by rfl

/-- Coordinatewise evaluation of `twoLayerG1`. -/
@[simp, grind =]
theorem twoLayerG1_apply (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
    (m : Fin (r 0)) (a : ℝ) (j : Fin (r 1)) :
    twoLayerG1 r θ x m a j = a * (θ 0).1 j m + (((θ 0).1 *ᵥ x) j + (θ 0).2 j) := by
  simp [twoLayerG1_def]

/-- `twoLayerG1 r θ x m a` equals the first-layer pre-activation at `x + a • e_m`. -/
theorem twoLayerG1_eq_preActivation (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (m : Fin (r 0)) (a : ℝ) :
    twoLayerG1 r θ x m a = preActivation r θ (x + a • Pi.single m 1) 0 := by
  rw [twoLayerG1_def, preActivation_zero, mulVec_add, mulVec_smul]; abel

/-- Auxiliary second-layer scalar bound `g^2_{k, m}(θ, t, x, a)` for `L_1` robustness. -/
def twoLayerG2 (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters) (y k : Fin (r (Fin.last 2)))
    (t : Fin (r 1) → ℝ) (x : Fin (r 0) → ℝ) (a : ℝ) (m : Fin (r 0)) : ℝ :=
  dotProduct (reluVec (((θ 1).1).transpose *ᵥ classContrast y k))
      (reluVec (twoLayerG1 r θ x m a)) -
    dotProduct (reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k)))
      (hadamard (twoLayerG1 r θ x m a) t) + dotProduct (classContrast y k) (θ 1).2

/-- Unapplied definition of `twoLayerG2`. -/
theorem twoLayerG2_def (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) (x : Fin (r 0) → ℝ) (a : ℝ) :
    twoLayerG2 r θ y k t x a = fun m ↦
      dotProduct (reluVec (((θ 1).1).transpose *ᵥ classContrast y k))
          (reluVec (twoLayerG1 r θ x m a)) -
        dotProduct (reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k)))
          (hadamard (twoLayerG1 r θ x m a) t) +
        dotProduct (classContrast y k) (θ 1).2 := by rfl

/-- Pointwise evaluation of `twoLayerG2`. -/
@[grind =]
theorem twoLayerG2_apply (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) (x : Fin (r 0) → ℝ) (a : ℝ) (m : Fin (r 0)) :
    twoLayerG2 r θ y k t x a m =
      dotProduct (reluVec (((θ 1).1).transpose *ᵥ classContrast y k))
          (reluVec (twoLayerG1 r θ x m a)) -
        dotProduct (reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k)))
          (hadamard (twoLayerG1 r θ x m a) t) +
        dotProduct (classContrast y k) (θ 1).2 := by rfl

/-- At the true class `k = y`, `twoLayerG2` vanishes identically. -/
@[simp]
theorem twoLayerG2_self (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (y : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) (x : Fin (r 0) → ℝ) (a : ℝ) (m : Fin (r 0)) :
    twoLayerG2 r θ y y t x a m = 0 := by
  have hrelu0 : reluVec (0 : Fin (r 1) → ℝ) = 0 := by ext j; simp
  simp [twoLayerG2_apply, hrelu0]

private def twoLayerLinCell (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ)
    (a : ℝ) (m : Fin (r 0)) (s : Fin (r 1) → ℝ) : ℝ :=
  dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (twoLayerG1 r θ x m a) +
    dotProduct (classContrast y k) (θ 1).2

private theorem corollary1DualObj_top_eq_sup'_g1 (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (s t : Fin (r 1) → ℝ) :
    corollary1DualObj r θ ∞ ρ x y k s t =
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerLinCell r θ x y k t ρ m s) (twoLayerLinCell r θ x y k t (-ρ) m s) := by
  let v : Fin (r 1) → ℝ := twoLayerP r θ y k s - twoLayerQ r θ y k t
  let c : Fin (r 0) → ℝ := ((θ 0).1).transpose *ᵥ v
  let d : ℝ := dotProduct v ((θ 0).1 *ᵥ x + (θ 0).2) + dotProduct (classContrast y k) (θ 1).2
  have hcoord (m : Fin (r 0)) (a : ℝ) : a * c m + d = twoLayerLinCell r θ x y k t a m s := by
    have hcm : c m = dotProduct v ((θ 0).1 *ᵥ Pi.single m 1) := by
      rw [mulVec_single_one]; simp only [c, mulVec, dotProduct, transpose_apply, Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcm, twoLayerLinCell, twoLayerG1_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [d]; ring
  have hsup_eq : ρ * lpNorm ∞ c + d = Finset.univ.sup' Finset.univ_nonempty
      (fun m : Fin (r 0) ↦ max (ρ * c m + d) ((-ρ) * c m + d)) := by
    rw [lpNorm_top_eq_sup']; refine le_antisymm ?_ ?_
    · obtain ⟨m₀, hm₀, hmax⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m : Fin (r 0) ↦ |c m|)
      rw [hmax]
      have h1 : ρ * |c m₀| = max (ρ * c m₀) ((-ρ) * c m₀) := by
        rw [neg_mul, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]
      rw [h1, ← max_add_add_right]
      exact Finset.le_sup' (fun m : Fin (r 0) ↦ max (ρ * c m + d) ((-ρ) * c m + d)) hm₀
    · refine Finset.sup'_le _ _ fun m hm ↦ ?_
      rw [max_add_add_right, neg_mul, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ |c i|) hm) hρ) d
  rw [corollary1DualObj_apply, add_assoc]
  change ρ * lpNorm ∞ c + d = _; rw [hsup_eq]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ ?_
  rw [hcoord m ρ, hcoord m (-ρ)]

private theorem bddAbove_and_sSup_unitBox_g1 (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) (t : Fin (r 1) → ℝ) (a : ℝ) (m : Fin (r 0)) :
    BddAbove (twoLayerLinCell r θ x y k t a m '' unitBox (Fin (r 1))) ∧
      sSup (twoLayerLinCell r θ x y k t a m '' unitBox (Fin (r 1))) =
        twoLayerG2 r θ y k t x a m := by
  let wPos : Fin (r 1) → ℝ := reluVec (((θ 1).1).transpose *ᵥ classContrast y k)
  let z : Fin (r 1) → ℝ := twoLayerG1 r θ x m a
  let C : ℝ := -dotProduct (twoLayerQ r θ y k t) z + dotProduct (classContrast y k) (θ 1).2
  have hfun : twoLayerLinCell r θ x y k t a m = fun s ↦ dotProduct (hadamard wPos s) z + C := by
    ext s; rw [twoLayerLinCell, twoLayerP_def, sub_dotProduct]; dsimp only [C, z]; ring
  have hbdd0 : BddAbove ((fun s : Fin (r 1) → ℝ ↦ dotProduct (hadamard wPos s) z) ''
      unitBox (Fin (r 1))) := by
    refine ⟨∑ j : Fin (r 1), wPos j * |z j|, ?_⟩; rintro _ ⟨s, hs, rfl⟩
    rw [mem_unitBox_iff] at hs; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hadamard_apply]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg (reluVec_nonneg _ j) (hs j).1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (reluVec_nonneg _ j) (hs j).2)
        (abs_nonneg _))
  obtain ⟨B₀, hB₀⟩ := hbdd0; rw [hfun]
  refine ⟨⟨B₀ + C, by rintro _ ⟨s, hs, rfl⟩; exact add_le_add_left (hB₀ ⟨s, hs, rfl⟩) C⟩, ?_⟩
  rw [csSup_image_add_const (nonempty_unitBox (Fin (r 1))) ⟨B₀, hB₀⟩ C,
    sSup_dotProduct_hadamard_unitBox (p := wPos) (fun j ↦ reluVec_nonneg _ j) z, twoLayerG2_apply]
  dsimp only [C, wPos, z]; rw [twoLayerQ_def, dotProduct_hadamard_comm, hadamard_comm t _]; ring

private theorem bddAbove_and_sSup_corollary1DualObj_unitBox (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t : Fin (r 1) → ℝ) :
    BddAbove ((fun s ↦ corollary1DualObj r θ ∞ ρ x y k s t) '' unitBox (Fin (r 1))) ∧
      sSup ((fun s ↦ corollary1DualObj r θ ∞ ρ x y k s t) '' unitBox (Fin (r 1))) =
        Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m) := by
  have hfun : (fun s ↦ corollary1DualObj r θ ∞ ρ x y k s t) =
      fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerLinCell r θ x y k t ρ m s) (twoLayerLinCell r θ x y k t (-ρ) m s) :=
    funext fun s ↦ corollary1DualObj_top_eq_sup'_g1 r θ x y k hρ s t
  rw [hfun]
  have hcell (m : Fin (r 0)) := by
    obtain ⟨hb₁, heq₁⟩ := bddAbove_and_sSup_unitBox_g1 r θ x y k t ρ m
    obtain ⟨hb₂, heq₂⟩ := bddAbove_and_sSup_unitBox_g1 r θ x y k t (-ρ) m
    obtain ⟨hb_max, heq_max⟩ := csSup_image_max (nonempty_unitBox (Fin (r 1))) hb₁ hb₂
    exact (⟨hb_max, heq_max.trans (by rw [heq₁, heq₂])⟩ :
      BddAbove ((fun s ↦
        max (twoLayerLinCell r θ x y k t ρ m s) (twoLayerLinCell r θ x y k t (-ρ) m s)) ''
          unitBox (Fin (r 1))) ∧
      sSup ((fun s ↦
        max (twoLayerLinCell r θ x y k t ρ m s) (twoLayerLinCell r θ x y k t (-ρ) m s)) ''
          unitBox (Fin (r 1))) =
        max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m))
  obtain ⟨hbdd, heq⟩ :=
    csSup_image_sup' (nonempty_unitBox (Fin (r 1))) Finset.univ_nonempty fun m _ ↦ (hcell m).1
  exact ⟨hbdd, heq.trans (Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ (hcell m).2)⟩

/-- Exact closed-form evaluation of the inner `s ∈ unitBox (Fin (r 1))` supremum of
`corollary1DualObj` for `q = ∞` (`p = 1`) via `twoLayerG2`. -/
theorem sSup_corollary1DualObj_unitBox (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t : Fin (r 1) → ℝ) :
    sSup ((fun s ↦ corollary1DualObj r θ ∞ ρ x y k s t) '' unitBox (Fin (r 1))) =
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m) :=
  (bddAbove_and_sSup_corollary1DualObj_unitBox r θ x y k hρ t).2

/-- Pointwise unit-box `L_1` robust upper bound for a two-layer ReLU network at any
`t ∈ unitBox (Fin (r 1))` and `0 ≤ ρ`. -/
theorem theorem2_twoLayer_l1_ub_of_mem_unitBox (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : Fin (r 1) → ℝ} (ht : t ∈ unitBox (Fin (r 1))) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m) := by
  obtain ⟨hbdd_s, hsup_s⟩ := bddAbove_and_sSup_corollary1DualObj_unitBox r θ x y k hρ t
  rw [corollary1_twoLayer_lp r θ x y k (q := ∞) inferInstance hρ, ← hsup_s]
  refine csSup_le ((nonempty_unitBox (Fin (r 1))).image _) ?_; rintro _ ⟨s, hs, rfl⟩
  let z₀ : Fin (r 1) → ℝ := (θ 0).1 *ᵥ x + (θ 0).2
  let wNeg : Fin (r 1) → ℝ := reluVec (-(((θ 1).1).transpose *ᵥ classContrast y k))
  have hbdd_t : BddBelow ((fun t' ↦
      ρ * lpNorm ∞ (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t')) +
        dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t') z₀ +
        dotProduct (classContrast y k) (θ 1).2) '' unitBox (Fin (r 1))) := by
    refine ⟨dotProduct (twoLayerP r θ y k s) z₀ - (∑ j : Fin (r 1), wNeg j * |z₀ j|) +
        dotProduct (classContrast y k) (θ 1).2, ?_⟩
    rintro _ ⟨t', ht', rfl⟩; rw [mem_unitBox_iff] at ht'
    have hnorm_nn : 0 ≤
        ρ * lpNorm ∞ (((θ 0).1).transpose *ᵥ (twoLayerP r θ y k s - twoLayerQ r θ y k t')) :=
      mul_nonneg hρ (lpNorm_nonneg ∞ _)
    have hq_le : dotProduct (twoLayerQ r θ y k t') z₀ ≤ ∑ j : Fin (r 1), wNeg j * |z₀ j| :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [twoLayerQ_def, hadamard_apply]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (reluVec_nonneg _ j) (ht' j).1)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (reluVec_nonneg _ j) (ht' j).2) (abs_nonneg _))
    dsimp only; rw [sub_dotProduct]; linarith
  exact (csInf_le hbdd_t ⟨t, ht, rfl⟩).trans (le_csSup hbdd_s ⟨s, hs, rfl⟩)

/-- Infimum-form `L_1` robust upper bound for a two-layer ReLU network over `lpBall 1 ρ`. -/
theorem theorem2_twoLayer_l1_ub (r : Fin 3 → ℕ) [NeZero (r 0)] (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      sInf ((fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m)) ''
          unitBox (Fin (r 1))) := by
  refine le_csInf ((nonempty_unitBox (Fin (r 1))).image _) ?_; rintro _ ⟨_, ht, rfl⟩
  exact theorem2_twoLayer_l1_ub_of_mem_unitBox r θ x y k hρ ht

/-- Certified `L_1`-ball classification criterion for a two-layer ReLU network: if the closed-form
upper bound at `t ∈ unitBox (Fin (r 1))` is strictly negative for every `k ≠ y`, then `y` strictly
dominates every competing class logit throughout `lpBall 1 ρ`. -/
theorem twoLayer_certified_class_of_rub_neg (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : Fin (r 1) → ℝ} (ht : t ∈ unitBox (Fin (r 1)))
    (hcert : ∀ k : Fin (r (Fin.last 2)), k ≠ y →
      (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
        max (twoLayerG2 r θ y k t x ρ m) (twoLayerG2 r θ y k t x (-ρ) m)) < 0)
    {δ : Fin (r 0) → ℝ} (hδ : δ ∈ lpBall 1 ρ) {k : Fin (r (Fin.last 2))} (hk : k ≠ y) :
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
      (theorem2_twoLayer_l1_ub_of_mem_unitBox r θ x y k hρ ht)).trans_lt (hcert k hk)
  rw [dotProduct_classContrast] at hlt; exact sub_lt_zero.mp hlt

/-- Sample-level two-layer `L_1` Robust Upper Bound (RUB) cross-entropy surrogate at
`t = signGate (preActivation r θ x 0)`. -/
noncomputable def twoLayerRubSampleLoss (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2))) (ρ : ℝ) : ℝ :=
  Real.log (∑ k : Fin (r (Fin.last 2)), Real.exp
    (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
      max (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x ρ m)
          (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x (-ρ) m)))

/-- Unapplied definition of `twoLayerRubSampleLoss`. -/
theorem twoLayerRubSampleLoss_def (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2))) :
    twoLayerRubSampleLoss r θ x y = fun ρ ↦
      Real.log (∑ k : Fin (r (Fin.last 2)), Real.exp
        (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x ρ m)
              (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x (-ρ) m))) := by rfl

/-- Pointwise evaluation of `twoLayerRubSampleLoss`. -/
@[grind =]
theorem twoLayerRubSampleLoss_apply (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2))) (ρ : ℝ) :
    twoLayerRubSampleLoss r θ x y ρ =
      Real.log (∑ k : Fin (r (Fin.last 2)), Real.exp
        (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (r 0) ↦
          max (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x ρ m)
              (twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x (-ρ) m))) := by rfl

/-- At zero perturbation radius `ρ = 0`, `twoLayerRubSampleLoss` equals nominal
`crossEntropyLoss y (networkOutput r θ x)`. -/
@[simp]
theorem twoLayerRubSampleLoss_zero_radius (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2))) :
    twoLayerRubSampleLoss r θ x y 0 = crossEntropyLoss y (networkOutput r θ x) := by
  rw [twoLayerRubSampleLoss_apply, crossEntropyLoss_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have hg2_zero (m : Fin (r 0)) :
      twoLayerG2 r θ y k (signGate (preActivation r θ x 0)) x 0 m =
        networkOutput r θ x k - networkOutput r θ x y := by
    have hg1 : twoLayerG1 r θ x m 0 = preActivation r θ x 0 := by
      rw [twoLayerG1_eq_preActivation, zero_smul, add_zero]
    rw [twoLayerG2_apply, hg1, hadamard_signGate_eq_reluVec,
      ← dotProduct_mulVec_reluVec_decomp, ← dotProduct_add, ← networkOutput_two,
      dotProduct_classContrast]
  simp only [neg_zero, max_self, hg2_zero, Finset.sup'_const]

/-- Dataset-level empirical two-layer `L_1` Robust Upper Bound (RUB) cross-entropy objective. -/
noncomputable def twoLayerRubEmpiricalLoss {N : ℕ} (r : Fin 3 → ℕ) [NeZero (r 0)] (ρ : ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last 2)))
    (θ : (reluMLPSpec r).Parameters) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, twoLayerRubSampleLoss r θ (data n).1 (data n).2 ρ

/-- Unapplied definition of `twoLayerRubEmpiricalLoss`. -/
theorem twoLayerRubEmpiricalLoss_def {N : ℕ} (r : Fin 3 → ℕ) [NeZero (r 0)] (ρ : ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last 2))) :
    twoLayerRubEmpiricalLoss r ρ data = fun θ ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, twoLayerRubSampleLoss r θ (data n).1 (data n).2 ρ := by rfl

/-- Pointwise evaluation of `twoLayerRubEmpiricalLoss`. -/
@[grind =]
theorem twoLayerRubEmpiricalLoss_apply {N : ℕ} (r : Fin 3 → ℕ) [NeZero (r 0)] (ρ : ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last 2)))
    (θ : (reluMLPSpec r).Parameters) :
    twoLayerRubEmpiricalLoss r ρ data θ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, twoLayerRubSampleLoss r θ (data n).1 (data n).2 ρ := by rfl

/-- At zero perturbation radius `ρ = 0`, `twoLayerRubEmpiricalLoss` coincides with
`nominalEmpiricalLoss r crossEntropyLoss data`. -/
@[simp]
theorem twoLayerRubEmpiricalLoss_zero_radius {N : ℕ} (r : Fin 3 → ℕ) [NeZero (r 0)]
    (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last 2)))
    (θ : (reluMLPSpec r).Parameters) :
    twoLayerRubEmpiricalLoss r 0 data θ = nominalEmpiricalLoss r crossEntropyLoss data θ := by
  rw [twoLayerRubEmpiricalLoss_apply, nominalEmpiricalLoss_apply]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ twoLayerRubSampleLoss_zero_radius r θ (data n).1 (data n).2

/-- Exact sample-level `L_1` cross-entropy upper bound over `lpBall 1 ρ` (`0 ≤ ρ`). -/
theorem sSup_crossEntropyLoss_le_twoLayerRubSampleLoss (r : Fin 3 → ℕ) [NeZero (r 0)]
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last 2)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ crossEntropyLoss y (networkOutput r θ (x + δ))) '' lpBall 1 ρ) ≤
      twoLayerRubSampleLoss r θ x y ρ := by
  refine (sSup_crossEntropyLoss_networkOutput_lpBall_le r θ x y (p := 1) le_rfl hρ).trans ?_
  have hself : sSup ((fun δ ↦ dotProduct (classContrast y y) (networkOutput r θ (x + δ))) ''
      lpBall 1 ρ) = 0 := by
    have himg : ((fun δ ↦ dotProduct (classContrast y y) (networkOutput r θ (x + δ))) ''
        lpBall 1 ρ) = {0} := by ext v; simp [nonempty_lpBall 1 hρ]
    rw [himg, csSup_singleton]
  rw [twoLayerRubSampleLoss_apply]
  refine crossEntropyLoss_le_log_sum_exp_of_sub_le y fun k ↦ ?_
  rw [hself, sub_zero]
  exact theorem2_twoLayer_l1_ub_of_mem_unitBox r θ x y k hρ
    (signGate_mem_unitBox (preActivation r θ x 0))

/-- Exact dataset-level `L_1` cross-entropy upper bound over `lpBall 1 ρ` (`0 ≤ ρ`). -/
theorem robustEmpiricalLoss_le_twoLayerRubEmpiricalLoss {N : ℕ} (r : Fin 3 → ℕ) [NeZero (r 0)]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last 2)))
    (θ : (reluMLPSpec r).Parameters) :
    robustEmpiricalLoss r crossEntropyLoss (lpBall 1 ρ) data θ ≤
      twoLayerRubEmpiricalLoss r ρ data θ := by
  rw [robustEmpiricalLoss_apply, twoLayerRubEmpiricalLoss_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n _ ↦
      sSup_crossEntropyLoss_le_twoLayerRubSampleLoss r θ (data n).1 (data n).2 hρ)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

end Papers.arxiv_2112_09279
