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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_09279.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Perturbation Balls, Dual-Norm Maximization, Monotone Loss Bounds, and aRUB

Formalizes Section 4 (`sec:ARUB`) and the `L_p`–`L_q` dual-norm and monotone loss reductions of
`arXiv:2112.09279v2` under standard Lean axioms:

1. **`L_p` perturbation balls, dual-norm linear maximization, and FGSM**:
   `lpNorm`, `lpBall`, exact `L_p`–`L_q` conjugate maximization `sSup_dotProduct_lpBall`
   (Eq. `robust_trick`), closed-form `L_1` maximization `sSup_dotProduct_lpBall_one`,
   empirical first-order loss maximization `empiricalLinearApprox_lpBall_eq`
   (Eq. `simple-approx-problem`), and Fast Gradient Sign Method attainment `fgsmPerturbation`.
2. **Class-contrast vectors, translation-invariant monotone loss bounds, and cross-entropy**:
   `classContrast`, worst-case loss upper bounds `sSup_loss_le_of_transInvariant_monotone` and
   `sInf_sSup_loss_le_of_transInvariant_monotone` (Eqs. `trans-invariant`, `ubloss1`–`ubloss3`),
   and `crossEntropyLoss` reduction over compact perturbation sets.
3. **Output-layer Fréchet Jacobian and Approximate Robust Upper Bound (aRUB)**:
   `networkJacobian`, `arubMarginApprox`, `arubCrossEntropyLoss`, `arubEmpiricalCrossEntropyLoss`
   (Eqs. `class-adversary`, `eq:approx-upper-bound`, `method1`), and the calculus identity
   `sSup_firstOrderNetworkMargin_lpBall_eq` linking `fderiv ℝ (networkOutput r θ) x` to
   `arubMarginApprox`.

## Main declarations

* `lpNorm`, `lpBall`, `isGreatest_dotProduct_lpBall`, `sSup_dotProduct_lpBall`,
  `sSup_dotProduct_lpBall_one`, `fgsmPerturbation`, `dotProduct_fgsmPerturbation_eq`,
  `empiricalLinearApprox_lpBall_eq`.
* `classContrast`, `sSup_loss_le_of_transInvariant_monotone`,
  `sInf_sSup_loss_le_of_transInvariant_monotone`, `crossEntropyLoss`,
  `sSup_crossEntropyLoss_le_of_isCompact`, `sSup_crossEntropyLoss_networkOutput_lpBall_le`.
* `networkJacobian`, `fderiv_networkOutput_eq_mulVec_networkJacobian`, `arubMarginApprox`,
  `sSup_firstOrderMargin_lpBall_eq_arubMarginApprox`,
  `sSup_firstOrderNetworkMargin_lpBall_eq`, `arubCrossEntropyLoss`,
  `arubEmpiricalCrossEntropyLoss`.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Section 4
(`sec:ARUB`, lines 222–261, Eqs. `simple-approx-problem`, `class-adversary`, `trans-invariant`,
`ubloss1`–`ubloss3`, `eq:approx-upper-bound`, `method1`) and Eq. `robust_trick` (line 445).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_09279

open scoped ENNReal NNReal
open Matrix

private theorem continuous_sum_univ_loss {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

/-! ### `L_p` norms, perturbation balls, dual-norm linear maximization, and FGSM -/

/-- Finite-dimensional `L_p` norm `‖x‖_p = ‖WithLp.toLp p x‖` on `ι → ℝ`. -/
noncomputable def lpNorm {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp p x‖

/-- Unapplied definition of `lpNorm`. -/
theorem lpNorm_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) :
    lpNorm (ι := ι) p = fun x ↦ ‖WithLp.toLp p x‖ := by rfl

/-- Evaluation of `lpNorm`. -/
@[grind =]
theorem lpNorm_apply {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) :
    lpNorm p x = ‖WithLp.toLp p x‖ := by rfl

/-- `lpNorm p x` is nonnegative for every exponent `p : ℝ≥0∞`. -/
theorem lpNorm_nonneg {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) :
    0 ≤ lpNorm p x := by
  rw [lpNorm_apply]
  exact PiLp.norm_nonneg' (WithLp.toLp p x)

/-- The `L_p` norm of the zero vector vanishes for every `p : ℝ≥0∞`. -/
@[simp]
theorem lpNorm_zero {ι : Type*} [Fintype ι] (p : ℝ≥0∞) :
    lpNorm p (0 : ι → ℝ) = 0 := by
  rw [lpNorm_apply]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Symmetry `‖-x‖_p = ‖x‖_p` for every `p : ℝ≥0∞`. -/
@[simp]
theorem lpNorm_neg {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) :
    lpNorm p (-x) = lpNorm p x := by
  rw [lpNorm_apply, lpNorm_apply]
  exact le_antisymm (PiLp.norm_mono fun i ↦ by simp) (PiLp.norm_mono fun i ↦ by simp)

/-- Positive homogeneity `‖c • x‖_p = c * ‖x‖_p` for `1 ≤ p` and `0 ≤ c`. -/
theorem lpNorm_smul_of_nonneg {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    lpNorm p (c • x) = c * lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_apply, lpNorm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]

/-- Explicit `L_1` norm formula `‖x‖_1 = ∑ i, |x i|`. -/
theorem lpNorm_one_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 1 x = ∑ i : ι, |x i| := by
  simp [lpNorm_apply, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- Explicit `L_2` norm formula `‖x‖_2 = √(∑ i, x i ^ 2)`. -/
theorem lpNorm_two_eq_sqrt_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 2 x = Real.sqrt (∑ i : ι, x i ^ 2) := by
  simp [lpNorm_apply, PiLp.norm_eq_of_L2]

/-- Explicit `L_∞` norm formula `‖x‖_∞ = ⨆ i, |x i|`. -/
theorem lpNorm_top_eq_ciSup {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm ∞ x = ⨆ i : ι, |x i| := by
  simp [lpNorm_apply, PiLp.norm_eq_ciSup, Real.norm_eq_abs]

/-- On a nonempty finite index type, `‖x‖_∞` equals the finite maximum of `|x i|`. -/
theorem lpNorm_top_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    lpNorm ∞ x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  rw [lpNorm_top_eq_ciSup]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (f := fun j : ι ↦ |x j|) (Set.finite_range _).bddAbove i

/-- Closed `L_p` perturbation ball `{δ : ι → ℝ | ‖δ‖_p ≤ ρ}` of radius `ρ`. -/
def lpBall {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (ρ : ℝ) : Set (ι → ℝ) :=
  {δ | lpNorm p δ ≤ ρ}

/-- Definition of `lpBall`. -/
theorem lpBall_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (ρ : ℝ) :
    lpBall (ι := ι) p ρ = {δ | lpNorm p δ ≤ ρ} := by rfl

/-- Membership characterization for `lpBall`. -/
@[simp, grind =]
theorem mem_lpBall_iff {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {ρ : ℝ} {δ : ι → ℝ} :
    δ ∈ lpBall p ρ ↔ lpNorm p δ ≤ ρ := by rfl

/-- For `1 ≤ p`, `lpBall p ρ` is the image of `Metric.closedBall 0 ρ` in `PiLp p` under
`WithLp.ofLp`. -/
theorem lpBall_eq_image_closedBall {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : ℝ) :
    lpBall (ι := ι) p ρ = WithLp.ofLp '' Metric.closedBall (0 : PiLp p (fun _ : ι ↦ ℝ)) ρ := by
  ext δ
  constructor
  · intro hδ
    rw [mem_lpBall_iff, lpNorm_apply] at hδ
    exact ⟨WithLp.toLp p δ, by simpa [Metric.mem_closedBall, dist_zero_right] using hδ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_lpBall_iff, lpNorm_apply]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- The zero perturbation belongs to `lpBall p ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_lpBall {ι : Type*} [Fintype ι] (p : ℝ≥0∞) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ι → ℝ) ∈ lpBall p ρ := by
  rw [mem_lpBall_iff, lpNorm_zero]
  exact hρ

/-- `lpBall p ρ` is nonempty whenever `0 ≤ ρ`. -/
theorem nonempty_lpBall {ι : Type*} [Fintype ι] (p : ℝ≥0∞) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (lpBall (ι := ι) p ρ).Nonempty :=
  ⟨0, zero_mem_lpBall p hρ⟩

/-- `lpBall p ρ` is convex over `ℝ` whenever `1 ≤ p`. -/
theorem convex_lpBall {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : ℝ) :
    Convex ℝ (lpBall (ι := ι) p ρ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  intro x hx y hy a b ha hb hab
  rw [mem_lpBall_iff] at hx hy ⊢
  rw [lpNorm_apply, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  calc ‖a • WithLp.toLp p x + b • WithLp.toLp p y‖
      ≤ ‖a • WithLp.toLp p x‖ + ‖b • WithLp.toLp p y‖ := norm_add_le _ _
    _ = a * lpNorm p x + b * lpNorm p y := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, lpNorm_apply]
    _ ≤ a * ρ + b * ρ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ := by linear_combination ρ * hab

/-- Continuity of `lpNorm p` on `ι → ℝ` for `1 ≤ p`. -/
private theorem continuous_lpNorm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (lpNorm (ι := ι) p) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_def]
  exact continuous_norm.comp (PiLp.continuous_toLp p (fun _ : ι ↦ ℝ))

/-- `lpBall p ρ` is compact in `ι → ℝ` whenever `1 ≤ p`. -/
theorem isCompact_lpBall {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : ℝ) :
    IsCompact (lpBall (ι := ι) p ρ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  by_cases hρ : 0 ≤ ρ
  · refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := -ρ) (b := ρ)) ?_ ?_
    · rw [lpBall_def]
      exact isClosed_le (continuous_lpNorm hp) continuous_const
    · intro δ hδ
      rw [mem_lpBall_iff, lpNorm_apply] at hδ
      rw [Set.mem_univ_pi]
      intro i
      have hi : |δ i| ≤ ρ :=
        (PiLp.norm_apply_le (WithLp.toLp p δ) i).trans hδ
      exact abs_le.mp hi
  · convert isCompact_empty
    ext δ
    simp only [mem_lpBall_iff, Set.mem_empty_iff_false, iff_false]
    intro hδ
    exact hρ ((lpNorm_nonneg p δ).trans hδ)

/-- `lpBall p ρ` is bounded whenever `1 ≤ p`. -/
theorem isBounded_lpBall {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : ℝ) :
    Bornology.IsBounded (lpBall (ι := ι) p ρ) :=
  (isCompact_lpBall hp ρ).isBounded

/-- Norm comparison `‖x‖_∞ ≤ ‖x‖_2` on any finite index type. -/
theorem lpNorm_top_le_lpNorm_two {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm ∞ x ≤ lpNorm 2 x := by
  rw [lpNorm_top_eq_ciSup]
  refine Real.iSup_le (fun i ↦ ?_) (lpNorm_nonneg 2 x)
  rw [lpNorm_apply]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- Norm comparison `‖x‖_1 ≤ √(card ι) * ‖x‖_2` on any finite index type. -/
theorem lpNorm_one_le_sqrt_card_mul_lpNorm_two {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 1 x ≤ Real.sqrt (Fintype.card ι) * lpNorm 2 x := by
  rw [lpNorm_one_eq_sum, lpNorm_apply]
  simpa only [Real.norm_eq_abs] using
    PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)

/-- Exact attainment of `max_{‖δ‖_p ≤ ρ} cᵀ δ = ρ ‖c‖_q` for Hölder-conjugate exponents `p, q`
and `0 ≤ ρ`. -/
theorem isGreatest_dotProduct_lpBall {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ι → ℝ) :
    IsGreatest ((fun δ : ι → ℝ ↦ dotProduct c δ) '' lpBall p ρ) (ρ * lpNorm q c) := by
  have : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  obtain ⟨v, hv_norm, hv_dot⟩ := ChanceConstrained.exists_piLp_norm_le_one_dotProduct_eq p q c
  refine ⟨⟨ρ • v, ?_, ?_⟩, ?_⟩
  · rw [mem_lpBall_iff, lpNorm_smul_of_nonneg hp1 hρ, lpNorm_apply]
    exact mul_le_of_le_one_right hρ hv_norm
  · dsimp only
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hv_dot, lpNorm_apply]
  · rintro _ ⟨δ, hδ, rfl⟩
    dsimp only
    rw [mem_lpBall_iff, lpNorm_apply] at hδ
    rw [dotProduct_comm, lpNorm_apply]
    exact (le_abs_self _).trans <|
      (ChanceConstrained.abs_dotProduct_le_piLp_norm_mul p q δ c).trans <|
        mul_le_mul_of_nonneg_right hδ (PiLp.norm_nonneg' _)

/-- Dual-norm maximization identity `sup_{‖δ‖_p ≤ ρ} cᵀ δ = ρ ‖c‖_q` for Hölder-conjugate
exponents `p, q` and `0 ≤ ρ` (Eq. `robust_trick`). -/
theorem sSup_dotProduct_lpBall {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ι → ℝ) :
    sSup ((fun δ : ι → ℝ ↦ dotProduct c δ) '' lpBall p ρ) = ρ * lpNorm q c :=
  (isGreatest_dotProduct_lpBall hpq hρ c).csSup_eq

/-- Affine dual-norm maximization identity `sup_{‖δ‖_p ≤ ρ} (a + cᵀ δ) = a + ρ ‖c‖_q`. -/
theorem sSup_add_dotProduct_lpBall {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : ℝ) (c : ι → ℝ) :
    sSup ((fun δ : ι → ℝ ↦ a + dotProduct c δ) '' lpBall p ρ) = a + ρ * lpNorm q c := by
  apply IsGreatest.csSup_eq
  obtain ⟨⟨δ₀, hδ₀, hval⟩, hub⟩ := isGreatest_dotProduct_lpBall hpq hρ c
  dsimp only at hval
  refine ⟨⟨δ₀, hδ₀, by dsimp only; rw [hval]⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  dsimp only
  exact add_le_add_right (hub ⟨δ, hδ, rfl⟩) a

/-- Empirical first-order loss maximization over `lpBall p ρ` (Eq. `simple-approx-problem`):
`(1 / N) ∑ₙ sup_{‖δ‖_p ≤ ρ} (ℓₙ + δᵀ gₙ) = (1 / N) ∑ₙ (ℓₙ + ρ ‖gₙ‖_q)`. -/
theorem empiricalLinearApprox_lpBall_eq {N : ℕ} {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) (ℓ : Fin N → ℝ) (g : Fin N → ι → ℝ) :
    (N : ℝ)⁻¹ * ∑ n : Fin N,
        sSup ((fun δ : ι → ℝ ↦ ℓ n + dotProduct δ (g n)) '' lpBall p ρ) =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (ℓ n + ρ * lpNorm q (g n)) := by
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcomm : (fun δ : ι → ℝ ↦ ℓ n + dotProduct δ (g n)) =
      fun δ : ι → ℝ ↦ ℓ n + dotProduct (g n) δ := by
    ext δ; rw [dotProduct_comm]
  rw [hcomm, sSup_add_dotProduct_lpBall hpq hρ]

/-- Closed-form `L_1`-ball linear maximization via signed coordinatewise evaluation:
`sup_{‖δ‖_1 ≤ ρ} cᵀ δ = max_m max(ρ * c m, -(ρ * c m))`. -/
theorem sSup_dotProduct_lpBall_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ι → ℝ) :
    sSup ((fun δ : ι → ℝ ↦ dotProduct c δ) '' lpBall 1 ρ) =
      Finset.univ.sup' Finset.univ_nonempty (fun m ↦ max (ρ * c m) (-(ρ * c m))) := by
  rw [sSup_dotProduct_lpBall (q := ∞) inferInstance hρ c, lpNorm_top_eq_sup']
  refine le_antisymm ?_ ?_
  · obtain ⟨m₀, hm₀, hsup⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m : ι ↦ |c m|)
    rw [hsup]
    have hmul : ρ * |c m₀| = max (ρ * c m₀) (-(ρ * c m₀)) := by
      rw [← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]
    rw [hmul]
    exact Finset.le_sup' (fun m ↦ max (ρ * c m) (-(ρ * c m))) hm₀
  · refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hmul : max (ρ * c m) (-(ρ * c m)) = ρ * |c m| := by
      rw [← abs_eq_max_neg, abs_mul, abs_of_nonneg hρ]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ |c i|) hm) hρ

/-- Fast Gradient Sign Method (FGSM) perturbation `δ⋆ = ρ sign(g)` for `L_∞` attacks. -/
noncomputable def fgsmPerturbation {ι : Type*} (ρ : ℝ) (g : ι → ℝ) : ι → ℝ :=
  fun i ↦ ρ * Real.sign (g i)

/-- Definition of `fgsmPerturbation`. -/
theorem fgsmPerturbation_def {ι : Type*} (ρ : ℝ) (g : ι → ℝ) :
    fgsmPerturbation ρ g = fun i ↦ ρ * Real.sign (g i) := by rfl

/-- Coordinatewise evaluation of `fgsmPerturbation`. -/
@[simp, grind =]
theorem fgsmPerturbation_apply {ι : Type*} (ρ : ℝ) (g : ι → ℝ) (i : ι) :
    fgsmPerturbation ρ g i = ρ * Real.sign (g i) := by rfl

/-- `fgsmPerturbation ρ g` lies in the `L_∞` ball of radius `ρ` whenever `0 ≤ ρ`. -/
theorem fgsmPerturbation_mem_lpBall_top {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : ι → ℝ) :
    fgsmPerturbation ρ g ∈ lpBall ∞ ρ := by
  rw [mem_lpBall_iff, lpNorm_apply, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hρ]
  intro i
  simp only [fgsmPerturbation_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_real_sign_le_one (g i)) hρ

/-- `fgsmPerturbation ρ g` achieves inner product `ρ * ‖g‖_1` against `g`, and hence maximizes
`δ ↦ δᵀ g` over `lpBall ∞ ρ`. -/
theorem dotProduct_fgsmPerturbation_eq {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : ι → ℝ) :
    dotProduct (fgsmPerturbation ρ g) g = ρ * lpNorm 1 g ∧
      IsGreatest ((fun δ : ι → ℝ ↦ dotProduct δ g) '' lpBall ∞ ρ) (ρ * lpNorm 1 g) := by
  have heval : dotProduct (fgsmPerturbation ρ g) g = ρ * lpNorm 1 g := by
    rw [lpNorm_one_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fgsmPerturbation_apply, mul_assoc, real_sign_mul_self]
  refine ⟨heval, ⟨⟨fgsmPerturbation ρ g, fgsmPerturbation_mem_lpBall_top hρ g, heval⟩, ?_⟩⟩
  rintro _ ⟨δ, hδ, rfl⟩
  dsimp only
  rw [dotProduct_comm]
  exact (isGreatest_dotProduct_lpBall (p := ∞) (q := 1) inferInstance hρ g).2 ⟨δ, hδ, rfl⟩

/-! ### Class-contrast vectors, monotone translation-invariant losses, cross-entropy, and aRUB -/

/-- Class-contrast vector `c_k = e_k - e_y` comparing candidate class `k` against true class `y`. -/
def classContrast {ι : Type*} [DecidableEq ι] (y k : ι) : ι → ℝ :=
  Pi.single k 1 - Pi.single y 1

/-- Definition of `classContrast`. -/
theorem classContrast_def {ι : Type*} [DecidableEq ι] (y k : ι) :
    classContrast y k = Pi.single k 1 - Pi.single y 1 := by rfl

/-- Coordinatewise evaluation of `classContrast`. -/
@[simp, grind =]
theorem classContrast_apply {ι : Type*} [DecidableEq ι] (y k i : ι) :
    classContrast y k i =
      (Pi.single k (1 : ℝ) : ι → ℝ) i - (Pi.single y (1 : ℝ) : ι → ℝ) i := by rfl

/-- Self-contrast `c_y = e_y - e_y` vanishes identically. -/
@[simp]
theorem classContrast_self {ι : Type*} [DecidableEq ι] (y : ι) :
    classContrast y y = 0 := by
  rw [classContrast_def, sub_self]

/-- Inner product with `classContrast y k` extracts the logit margin `z k - z y`. -/
@[simp]
theorem dotProduct_classContrast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y k : ι) (z : ι → ℝ) :
    dotProduct (classContrast y k) z = z k - z y := by
  simp [classContrast_def, sub_dotProduct]

/-- Right-side inner product with `classContrast y k` extracts `z k - z y`. -/
@[simp]
theorem classContrast_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (y k : ι) :
    dotProduct z (classContrast y k) = z k - z y := by
  rw [dotProduct_comm, dotProduct_classContrast]

/-- Worst-case loss upper bound via shift invariance and coordinatewise monotonicity on
target-anchored vectors (`u y = 0`) (Eqs. `ubloss1`–`ubloss3`): for any nonempty uncertainty set
`U`, `sup_{δ ∈ U} L(y, f(δ)) ≤ L(y, k ↦ sup_{δ ∈ U} c_kᵀ f(δ))`. -/
theorem sSup_loss_le_of_transInvariant_monotone {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → (ι → ℝ) → ℝ} (y : ι)
    (htrans : ∀ (z : ι → ℝ) (c : ℝ), L y (fun k ↦ z k - c) = L y z)
    (hmono : ∀ u v : ι → ℝ, u y = 0 → v y = 0 → (∀ k, u k ≤ v k) → L y u ≤ L y v)
    {U : Set α} (hU : U.Nonempty) (f : α → ι → ℝ)
    (hbdd : ∀ k : ι, BddAbove ((fun δ ↦ dotProduct (classContrast y k) (f δ)) '' U)) :
    sSup ((fun δ ↦ L y (f δ)) '' U) ≤
      L y (fun k ↦ sSup ((fun δ ↦ dotProduct (classContrast y k) (f δ)) '' U)) := by
  have hvy : sSup ((fun δ ↦ dotProduct (classContrast y y) (f δ)) '' U) = 0 := by
    have himg : ((fun δ ↦ dotProduct (classContrast y y) (f δ)) '' U) = {0} := by
      ext t
      simp [hU]
    rw [himg, csSup_singleton]
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  dsimp only
  rw [← htrans (f δ) (f δ y)]
  refine hmono _ _ (sub_self _) hvy fun k ↦ ?_
  rw [← dotProduct_classContrast]
  exact le_csSup (hbdd k) ⟨δ, hδ, rfl⟩

/-- Min-max parameter-infimum form of `sSup_loss_le_of_transInvariant_monotone` over a nonempty
parameter set `T : Set Θ` (Eqs. `ubloss1`–`ubloss3`). -/
theorem sInf_sSup_loss_le_of_transInvariant_monotone {Θ α ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : ι → (ι → ℝ) → ℝ} (y : ι)
    (htrans : ∀ (z : ι → ℝ) (c : ℝ), L y (fun k ↦ z k - c) = L y z)
    (hmono : ∀ u v : ι → ℝ, u y = 0 → v y = 0 → (∀ k, u k ≤ v k) → L y u ≤ L y v)
    {T : Set Θ} (hT : T.Nonempty) {U : Set α} (hU : U.Nonempty) (f : Θ → α → ι → ℝ)
    (hbdd : ∀ θ ∈ T, ∀ k : ι,
      BddAbove ((fun δ ↦ dotProduct (classContrast y k) (f θ δ)) '' U))
    (hbelow : BddBelow ((fun θ : Θ ↦ sSup ((fun δ ↦ L y (f θ δ)) '' U)) '' T)) :
    sInf ((fun θ : Θ ↦ sSup ((fun δ ↦ L y (f θ δ)) '' U)) '' T) ≤
      sInf ((fun θ : Θ ↦
        L y (fun k ↦ sSup ((fun δ ↦ dotProduct (classContrast y k) (f θ δ)) '' U))) '' T) := by
  refine le_csInf (hT.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact (csInf_le hbelow ⟨θ, hθ, rfl⟩).trans
    (sSup_loss_le_of_transInvariant_monotone y htrans hmono hU (f θ) (hbdd θ hθ))

/-- Softmax cross-entropy classification loss `log (∑_k exp (z_k - z_y))`. -/
noncomputable def crossEntropyLoss {ι : Type*} [Fintype ι] (y : ι) (z : ι → ℝ) : ℝ :=
  Real.log (∑ k : ι, Real.exp (z k - z y))

/-- Unapplied definition of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {ι : Type*} [Fintype ι] (y : ι) :
    crossEntropyLoss y = fun z ↦ Real.log (∑ k : ι, Real.exp (z k - z y)) := by rfl

/-- Evaluation of `crossEntropyLoss`. -/
@[simp, grind =]
theorem crossEntropyLoss_apply {ι : Type*} [Fintype ι] (y : ι) (z : ι → ℝ) :
    crossEntropyLoss y z = Real.log (∑ k : ι, Real.exp (z k - z y)) := by rfl

/-- The softmax denominator `∑_k exp(z_k - z_y)` is always at least `1`. -/
private theorem one_le_sum_exp_sub {ι : Type*} [Fintype ι] (y : ι) (z : ι → ℝ) :
    1 ≤ ∑ k : ι, Real.exp (z k - z y) := by
  calc (1 : ℝ) = Real.exp (z y - z y) := by simp
    _ ≤ ∑ k : ι, Real.exp (z k - z y) :=
        Finset.single_le_sum (f := fun k : ι ↦ Real.exp (z k - z y))
          (fun k _ ↦ Real.exp_nonneg _) (Finset.mem_univ y)

/-- `crossEntropyLoss y z` is nonnegative for every target class `y` and logit vector `z`. -/
theorem crossEntropyLoss_nonneg {ι : Type*} [Fintype ι] (y : ι) (z : ι → ℝ) :
    0 ≤ crossEntropyLoss y z := by
  rw [crossEntropyLoss_apply, ← Real.log_one]
  exact Real.log_le_log zero_lt_one (one_le_sum_exp_sub y z)

/-- Shift invariance `crossEntropyLoss y (z - c 1) = crossEntropyLoss y z`
(Eq. `trans-invariant`). -/
theorem crossEntropyLoss_transInvariant {ι : Type*} [Fintype ι] (y : ι) (z : ι → ℝ) (c : ℝ) :
    crossEntropyLoss y (fun k ↦ z k - c) = crossEntropyLoss y z := by
  simp only [crossEntropyLoss_apply, sub_sub_sub_cancel_right]

/-- Margin monotonicity of `crossEntropyLoss`: if `u_k - u_y ≤ v_k - v_y` for every `k`, then
`crossEntropyLoss y u ≤ crossEntropyLoss y v`. -/
theorem crossEntropyLoss_marginMonotone {ι : Type*} [Fintype ι] (y : ι) {u v : ι → ℝ}
    (h : ∀ k : ι, u k - u y ≤ v k - v y) :
    crossEntropyLoss y u ≤ crossEntropyLoss y v := by
  rw [crossEntropyLoss_apply, crossEntropyLoss_apply]
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_sum_exp_sub y u)) ?_
  exact Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr (h k)

/-- Upper-bounding every class margin `z_k - z_y ≤ B_k` bounds `crossEntropyLoss y z` by
`log (∑_k exp B_k)`. -/
theorem crossEntropyLoss_le_log_sum_exp_of_sub_le {ι : Type*} [Fintype ι] (y : ι)
    {z B : ι → ℝ} (hB : ∀ k : ι, z k - z y ≤ B k) :
    crossEntropyLoss y z ≤ Real.log (∑ k : ι, Real.exp (B k)) := by
  rw [crossEntropyLoss_apply]
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_sum_exp_sub y z)) ?_
  exact Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr (hB k)

/-- `crossEntropyLoss y` is continuous in the logit vector `z`. -/
theorem continuous_crossEntropyLoss {ι : Type*} [Fintype ι] (y : ι) :
    Continuous (crossEntropyLoss y) := by
  rw [crossEntropyLoss_def]
  refine Continuous.log ?_ (fun z ↦ (zero_lt_one.trans_le (one_le_sum_exp_sub y z)).ne')
  exact continuous_sum_univ_loss fun k ↦
    Real.continuous_exp.comp ((continuous_apply k).sub (continuous_apply y))

/-- Over any nonempty compact uncertainty set `U` and continuous logit map `f`, the worst-case
cross-entropy loss is bounded above by evaluating `crossEntropyLoss` at the vector of worst-case
class margins. -/
theorem sSup_crossEntropyLoss_le_of_isCompact {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] (y : ι) {U : Set α} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) {f : α → ι → ℝ} (hf : Continuous f) :
    sSup ((fun δ ↦ crossEntropyLoss y (f δ)) '' U) ≤
      crossEntropyLoss y (fun k ↦ sSup ((fun δ ↦ dotProduct (classContrast y k) (f δ)) '' U)) := by
  refine sSup_loss_le_of_transInvariant_monotone y (crossEntropyLoss_transInvariant y)
    (fun u v huy hvy huv ↦ crossEntropyLoss_marginMonotone y fun k ↦ by
      simpa [huy, hvy] using huv k) hU_ne f fun k ↦ ?_
  have hcont : Continuous (fun δ : α ↦ dotProduct (classContrast y k) (f δ)) := by
    simp only [dotProduct_classContrast]
    exact ((continuous_apply k).comp hf).sub ((continuous_apply y).comp hf)
  exact (hU_comp.image hcont).bddAbove

/-- Specialization of `sSup_crossEntropyLoss_le_of_isCompact` to `networkOutput r θ (x + δ)` over
`lpBall p ρ` for `1 ≤ p` and `0 ≤ ρ`. -/
theorem sSup_crossEntropyLoss_networkOutput_lpBall_le {L : ℕ} (r : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (y : Fin (r (Fin.last L)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun δ ↦ crossEntropyLoss y (networkOutput r θ (x + δ))) '' lpBall p ρ) ≤
      crossEntropyLoss y (fun k ↦
        sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) ''
          lpBall p ρ)) :=
  sSup_crossEntropyLoss_le_of_isCompact y (nonempty_lpBall p hρ) (isCompact_lpBall hp ρ)
    ((continuous_networkOutput r θ).comp (continuous_const.add continuous_id))

/-- Input Fréchet Jacobian matrix `∇_x z^L(θ, x)` of `networkOutput r θ` at `x : Fin (r 0) → ℝ`,
whose `(k, m)` entry is `fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x (Pi.single m 1)`. -/
noncomputable def networkJacobian {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) : Matrix (Fin (r (Fin.last L))) (Fin (r 0)) ℝ :=
  Matrix.of fun k m ↦ fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x (Pi.single m 1)

/-- Entrywise evaluation of `networkJacobian`. -/
@[simp, grind =]
theorem networkJacobian_apply {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (k : Fin (r (Fin.last L))) (m : Fin (r 0)) :
    networkJacobian r θ x k m =
      fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x (Pi.single m 1) := by rfl

private theorem pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) :
    δ = ∑ m : ι, δ m • Pi.single m (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

/-- When `networkOutput r θ` is Fréchet-differentiable at `x`, its Fréchet derivative applied to any
perturbation `δ` coincides with matrix multiplication `networkJacobian r θ x *ᵥ δ`. -/
theorem fderiv_networkOutput_eq_mulVec_networkJacobian {L : ℕ} (r : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hdiff : DifferentiableAt ℝ (networkOutput r θ) x) (δ : Fin (r 0) → ℝ) :
    fderiv ℝ (networkOutput r θ) x δ = networkJacobian r θ x *ᵥ δ := by
  ext k
  let π : (Fin (r (Fin.last L)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hk_fderiv :
      fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x =
        π.comp (fderiv ℝ (networkOutput r θ) x) :=
    (π.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hδ := congrArg (fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x) (pi_eq_sum_single δ)
  rw [map_sum] at hδ
  have hcoord : fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x δ =
      (networkJacobian r θ x *ᵥ δ) k := by
    rw [hδ, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, networkJacobian_apply]
  have happ : fderiv ℝ (fun x' ↦ networkOutput r θ x' k) x δ =
      fderiv ℝ (networkOutput r θ) x δ k :=
    congrArg (fun T : (Fin (r 0) → ℝ) →L[ℝ] ℝ ↦ T δ) hk_fderiv
  exact happ.symm.trans hcoord

/-- First-order Approximate Robust Upper Bound (aRUB) class-margin surrogate
`c_kᵀ z + ρ ‖Jᵀ c_k‖_q` for output logits `z` and output-layer input Jacobian `J`
(Eq. `class-adversary`). -/
noncomputable def arubMarginApprox {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) (k : κ) : ℝ :=
  dotProduct (classContrast y k) z + ρ * lpNorm q (J.transpose *ᵥ classContrast y k)

/-- Unapplied definition of `arubMarginApprox`. -/
theorem arubMarginApprox_def {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubMarginApprox q ρ y z J = fun k ↦
      dotProduct (classContrast y k) z + ρ * lpNorm q (J.transpose *ᵥ classContrast y k) := by
  rfl

/-- Evaluation of `arubMarginApprox`. -/
@[grind =]
theorem arubMarginApprox_apply {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) (k : κ) :
    arubMarginApprox q ρ y z J k =
      dotProduct (classContrast y k) z + ρ * lpNorm q (J.transpose *ᵥ classContrast y k) := by
  rfl

/-- At the true class `k = y`, `arubMarginApprox` vanishes identically. -/
@[simp]
theorem arubMarginApprox_self {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubMarginApprox q ρ y z J y = 0 := by
  rw [arubMarginApprox_apply, classContrast_self, zero_dotProduct, Matrix.mulVec_zero,
    lpNorm_zero, mul_zero, add_zero]

/-- Exact maximization of the linearized class margin `δ ↦ c_kᵀ (z + J δ)` over `lpBall p ρ`
yields `arubMarginApprox q ρ y z J k` for Hölder-conjugate `p, q` and `0 ≤ ρ`. -/
theorem sSup_firstOrderMargin_lpBall_eq_arubMarginApprox {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) (k : κ) :
    sSup ((fun δ : μ → ℝ ↦ dotProduct (classContrast y k) (z + J *ᵥ δ)) '' lpBall p ρ) =
      arubMarginApprox q ρ y z J k := by
  have hlin : (fun δ : μ → ℝ ↦ dotProduct (classContrast y k) (z + J *ᵥ δ)) =
      fun δ : μ → ℝ ↦
        dotProduct (classContrast y k) z + dotProduct (J.transpose *ᵥ classContrast y k) δ := by
    ext δ
    rw [dotProduct_add, dotProduct_mulVec, mulVec_transpose]
  rw [hlin, sSup_add_dotProduct_lpBall hpq hρ, arubMarginApprox_apply]

/-- At any input `x` where `networkOutput r θ` is Fréchet-differentiable, maximizing the genuine
first-order Taylor expansion `δ ↦ c_kᵀ (z^L(θ, x) + D_x z^L(θ, x)(δ))` over `lpBall p ρ` equals
`arubMarginApprox q ρ y (networkOutput r θ x) (networkJacobian r θ x) k` (Eq. `class-adversary`). -/
theorem sSup_firstOrderNetworkMargin_lpBall_eq {L : ℕ} (r : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec r).Parameters) {x : Fin (r 0) → ℝ}
    (hdiff : DifferentiableAt ℝ (networkOutput r θ) x) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {ρ : ℝ} (hρ : 0 ≤ ρ) (y k : Fin (r (Fin.last L))) :
    sSup ((fun δ : Fin (r 0) → ℝ ↦
        dotProduct (classContrast y k)
          (networkOutput r θ x + fderiv ℝ (networkOutput r θ) x δ)) '' lpBall p ρ) =
      arubMarginApprox q ρ y (networkOutput r θ x) (networkJacobian r θ x) k := by
  have heq : (fun δ : Fin (r 0) → ℝ ↦
      dotProduct (classContrast y k)
        (networkOutput r θ x + fderiv ℝ (networkOutput r θ) x δ)) =
      fun δ ↦ dotProduct (classContrast y k)
        (networkOutput r θ x + networkJacobian r θ x *ᵥ δ) := by
    ext δ; rw [fderiv_networkOutput_eq_mulVec_networkJacobian r θ hdiff δ]
  rw [heq, sSup_firstOrderMargin_lpBall_eq_arubMarginApprox hpq hρ]

/-- Sample-level aRUB softmax cross-entropy surrogate
`log (∑_k exp (c_kᵀ z + ρ ‖Jᵀ c_k‖_q))` (Eqs. `eq:approx-upper-bound`, `method1`). -/
noncomputable def arubCrossEntropyLoss {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) : ℝ :=
  Real.log (∑ k : κ, Real.exp (arubMarginApprox q ρ y z J k))

/-- Definition of `arubCrossEntropyLoss`. -/
theorem arubCrossEntropyLoss_def {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubCrossEntropyLoss q ρ y z J =
      Real.log (∑ k : κ, Real.exp (arubMarginApprox q ρ y z J k)) := by rfl

/-- Evaluation of `arubCrossEntropyLoss`. -/
@[grind =]
theorem arubCrossEntropyLoss_apply {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubCrossEntropyLoss q ρ y z J =
      Real.log (∑ k : κ, Real.exp (arubMarginApprox q ρ y z J k)) := by rfl

/-- `arubCrossEntropyLoss` coincides with `crossEntropyLoss y` evaluated on `arubMarginApprox`. -/
theorem arubCrossEntropyLoss_eq_crossEntropyLoss {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] (q : ℝ≥0∞) (ρ : ℝ) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubCrossEntropyLoss q ρ y z J = crossEntropyLoss y (arubMarginApprox q ρ y z J) := by
  rw [arubCrossEntropyLoss_apply, crossEntropyLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [arubMarginApprox_self, sub_zero]

/-- At zero perturbation radius `ρ = 0`, `arubCrossEntropyLoss` reduces to nominal
`crossEntropyLoss`. -/
@[simp]
theorem arubCrossEntropyLoss_zero_radius {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (q : ℝ≥0∞) (y : κ) (z : κ → ℝ) (J : Matrix κ μ ℝ) :
    arubCrossEntropyLoss q 0 y z J = crossEntropyLoss y z := by
  rw [arubCrossEntropyLoss_apply, crossEntropyLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [arubMarginApprox_apply, zero_mul, add_zero, dotProduct_classContrast]

/-- Dataset-level empirical aRUB softmax cross-entropy training objective (Eq. `method1`) using the
Fréchet Jacobian `networkJacobian r θ (data n).1`. -/
noncomputable def arubEmpiricalCrossEntropyLoss {L N : ℕ} (r : Fin (L + 1) → ℕ)
    (q : ℝ≥0∞) (ρ : ℝ) (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last L)))
    (θ : (reluMLPSpec r).Parameters) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    arubCrossEntropyLoss q ρ (data n).2
      (networkOutput r θ (data n).1) (networkJacobian r θ (data n).1)

/-- Evaluation of `arubEmpiricalCrossEntropyLoss`. -/
@[grind =]
theorem arubEmpiricalCrossEntropyLoss_apply {L N : ℕ} (r : Fin (L + 1) → ℕ)
    (q : ℝ≥0∞) (ρ : ℝ) (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last L)))
    (θ : (reluMLPSpec r).Parameters) :
    arubEmpiricalCrossEntropyLoss r q ρ data θ =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        arubCrossEntropyLoss q ρ (data n).2
          (networkOutput r θ (data n).1) (networkJacobian r θ (data n).1) := by rfl

/-- At zero perturbation radius `ρ = 0`, `arubEmpiricalCrossEntropyLoss` coincides with
`nominalEmpiricalLoss r crossEntropyLoss data`. -/
@[simp]
theorem arubEmpiricalCrossEntropyLoss_zero_radius {L N : ℕ} (r : Fin (L + 1) → ℕ)
    (q : ℝ≥0∞) (data : Fin N → (Fin (r 0) → ℝ) × Fin (r (Fin.last L)))
    (θ : (reluMLPSpec r).Parameters) :
    arubEmpiricalCrossEntropyLoss r q 0 data θ =
      nominalEmpiricalLoss r crossEntropyLoss data θ := by
  rw [arubEmpiricalCrossEntropyLoss_apply, nominalEmpiricalLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact arubCrossEntropyLoss_zero_radius q _ _ _

end Papers.arxiv_2112_09279
