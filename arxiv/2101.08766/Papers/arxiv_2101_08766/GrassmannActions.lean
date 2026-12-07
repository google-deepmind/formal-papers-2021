module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_08766.FokkerPlanckStationary

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grassmann Path-Integral Actions and Supersymmetry Invariances

Formalization of the MSRJD and Onsager–Machlup Grassmann path-integral actions, Stratonovich
functional Jacobian determinants, and BRST / extended Parisi–Sourlas ($\mathrm{PS}_1$,
$\mathrm{PS}_2$, $\mathrm{PS}_{\mathrm{OM}}$) supersymmetry invariances for overdamped
non-equilibrium Langevin dynamics (`arXiv:2101.08766v4`).

## Main declarations

* Noises & Fréchet operators: `forwardNoise`, `adjointNoise`, `revAdjointNoise`,
  `forwardFrechetOp`, `adjointTransposeFrechetOp`, `revAdjointFrechetOp`.
* Lagrangians & actions: `susyLagrangian`, `susyAction`, `adjointSusyLagrangian`,
  `adjointSusyAction`, `factorizedAdjointSusyLagrangian`, `factorizedAdjointSusyAction`,
  `onsagerMachlupLagrangian`, `factorizedAdjointOnsagerMachlupLagrangian`, `msrLagrangian`,
  `msrAction`, plus reversible limit, factorization, and optimal-response reductions.
* Jacobians & SUSY invariances: `jacobianTrace`, `jacobianExponent_eq_adjoint_effective_exponent`,
  `stratonovichGrassmannMatrix`, `det_stratonovichGrassmannMatrix`,
  `brstVariationSusyLagrangian_eq_zero`, `brstVariationOnsagerMachlup_eq_zero`,
  `ps1VariationFactorizedAdjointSusy_eq_zero`, `ps2VariationFactorizedAdjointSusy_eq_zero`,
  `ps1VariationAdjointSusy_eq_deriv`, `ps1VariationAdjointSusyAction_eq_sub`,
  `psOMVariationFactorizedAdjointOM_eq_zero`, `exteriorAlgebraGrassmannWitness`.

## Source correspondence (`KPZ_symmetries_short_8.tex`)

* Eq. (5) (line 415), Footnote 1: `forwardNoise`, `forwardFrechetOp`.
* Eqs. (7)–(10) (lines 470–569), Footnote 2: `susyLagrangian`,
  `susyAction`, `brstVariationSusyLagrangian_eq_zero`, `adjointSusyLagrangian`,
  `adjointSusyAction`, `adjointNoise`, `adjointTransposeFrechetOp`,
  `reversible_susyLagrangian_eq_adjoint`.
* Eq. (11) (line 612), Footnotes 3–4: `jacobianTrace`,
  `jacobianExponent_eq_adjoint_effective_exponent`, `stratonovichGrassmannMatrix`,
  `det_stratonovichGrassmannMatrix` (Footnote 4 sum-vs-product discrepancy at line 690 vs
  lines 677–685, refuted by `footnote4_literal_formula_counterexample` on
  $N = 2, \iota = \mathrm{Fin}\,1$).
* Eqs. (12)–(13) (lines 760–809):
  `ps1VariationAdjointSusy_eq_deriv`, `ps1VariationAdjointSusyAction_eq_sub`,
  `ps1VariationFactorizedAdjointSusy_eq_zero`, `ps2VariationFactorizedAdjointSusy_eq_zero`.
* Eqs. (19)–(22) (lines 974–1131) & Onsager–Machlup:
  `factorizedAdjointSusyLagrangian`, `factorizedAdjointSusyAction`, `revAdjointNoise`,
  `revAdjointFrechetOp`, `factorizedAdjointSusyLagrangian_eq_product_form`,
  `onsagerMachlupLagrangian`, `factorizedAdjointOnsagerMachlupLagrangian`,
  `brstVariationOnsagerMachlup_eq_zero`, `psOMVariationFactorizedAdjointOM_eq_zero`,
  `msrLagrangian`, `msrAction`.
-/

public section

open ProbabilityTheory Matrix Superalgebra CliffordAlgebra MeasureTheory intervalIntegral

namespace Papers.arxiv_2101_08766

/-! ### Private superalgebraic summation helpers -/

section PrivateSuperalgebraHelpers
variable {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [Algebra ℝ A]

private lemma sum_symm_mul_odd_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (C : ι → ι → ℝ) (hC : ∀ i j : ι, C i j = C j i) (ξ : ι → A) (hξ : ∀ i : ι, ξ i ∈ 𝒜 1) :
    ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j) = 0 := by
  set S : A := ∑ i : ι, ∑ j : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j)
  have hS : S = -S := by
    calc S = ∑ j : ι, ∑ i : ι, algebraMap ℝ A (C i j) * (ξ i * ξ j) := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, -(algebraMap ℝ A (C i j) * (ξ i * ξ j)) := Finset.sum_congr rfl
        fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hC j i, odd_mul_odd_comm (hξ j) (hξ i), mul_neg]
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  simpa [smul_smul] using congr_arg ((2 : ℝ)⁻¹ • ·)
    (show (2 : ℝ) • S = 0 by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hS)

private lemma sum_transpose_odd_eq_neg {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (M : ι → ι → ℝ) (ψ psiBar : ι → A) (hψ : ∀ i : ι, ψ i ∈ 𝒜 1)
    (hpsiBar : ∀ i : ι, psiBar i ∈ 𝒜 1) :
    ∑ i : ι, psiBar i * ∑ j : ι, M i j • ψ j = -∑ i : ι, ψ i * ∑ j : ι, M j i • psiBar j := by
  calc ∑ i : ι, psiBar i * ∑ j : ι, M i j • ψ j
      = ∑ j : ι, ∑ i : ι, psiBar i * (M i j • ψ j) := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    _ = ∑ i : ι, ∑ j : ι, -(ψ i * (M j i • psiBar j)) := Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes, ← mul_assoc,
            odd_mul_odd_comm (hpsiBar j) (hψ i), neg_mul, mul_assoc, Algebra.commutes]
    _ = -∑ i : ι, ψ i * ∑ j : ι, M j i • psiBar j := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma sum_odd_hessian_second_var_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] (C : ι → ι → ℝ) (hC : ∀ j k : ι, C j k = C k j) (a : A) (ξ : ι → A)
    (hξ : ∀ i : ι, ξ i ∈ 𝒜 1) :
    (∑ j : ι, ∑ k : ι, (a * ξ k) * algebraMap ℝ A (C j k) * ξ j) = 0 := by
  have hrew : (∑ j : ι, ∑ k : ι, (a * ξ k) * algebraMap ℝ A (C j k) * ξ j) =
      a * ∑ j : ι, ∑ k : ι, algebraMap ℝ A (C j k) * (ξ j * ξ k) := by
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc a (ξ j), mul_assoc a, ← Algebra.commutes, mul_assoc (algebraMap ℝ A _), hC k j]
  rw [hrew, sum_symm_mul_odd_eq_zero C hC ξ hξ, mul_zero]

omit [Fintype ι] in
private lemma coordPartial_langevinDrift [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i j : ι)
    (hH : DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial i H (Function.update x j u)) (x j))
    (hg : DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update x j u) i) (x j)) :
    coordPartial j (fun y ↦ langevinDrift H g y i) x =
      -coordPartial j (coordPartial i H) x + coordPartial j (fun y ↦ g y i) x := by
  rw [show (fun y ↦ langevinDrift H g y i) = fun y ↦ -coordPartial i H y + g y i from
    funext fun y ↦ langevinDrift_apply H g y i, coordPartial_add_at j hH.neg hg,
    coordPartial_neg_at]

private lemma sum_alg_mul_bar (a : A) (f : ι → ℝ) (bar : ι → A) :
    (∑ j : ι, (a * bar j) * algebraMap ℝ A (f j)) =
      a * ∑ j : ι, algebraMap ℝ A (f j) * bar j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc a, Algebra.commutes]

private lemma ps_hHat_dNoise_identity (T hHat : ℝ) (dfH dfg : ι → ℝ) (eps dotBar : A)
    (bar : ι → A) :
    algebraMap ℝ A hHat * (eps * algebraMap ℝ A T * dotBar -
        ∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (-dfH j + dfg j)) =
      eps * (algebraMap ℝ A (T * hHat) * (dotBar + (∑ j : ι, algebraMap ℝ A (dfH j) * bar j) -
        ∑ j : ι, algebraMap ℝ A (dfg j) * bar j)) := by
  rw [show (∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (-dfH j + dfg j)) =
      (eps * algebraMap ℝ A T) * (-(∑ j : ι, algebraMap ℝ A (dfH j) * bar j) +
        ∑ j : ι, algebraMap ℝ A (dfg j) * bar j) by
      simp only [map_add, map_neg, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, sum_alg_mul_bar],
    ← mul_sub, ← mul_assoc (algebraMap ℝ A hHat), ← mul_assoc (algebraMap ℝ A hHat),
    Algebra.commutes hHat eps, mul_assoc eps (algebraMap ℝ A hHat) (algebraMap ℝ A T),
    ← map_mul (algebraMap ℝ A), mul_comm hHat T, mul_assoc eps]
  congr 2; abel

private lemma ps_invT_cancel_left {T : ℝ} (hT : T ≠ 0) (r : ℝ) (eps X : A) :
    algebraMap ℝ A (1 / T) * ((eps * algebraMap ℝ A T * X) * algebraMap ℝ A r) =
      eps * (algebraMap ℝ A r * X) := by
  rw [← mul_assoc (algebraMap ℝ A (1 / T)), ← mul_assoc (algebraMap ℝ A (1 / T)),
    ← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) eps,
    mul_assoc eps (algebraMap ℝ A (1 / T)), ← map_mul, one_div_mul_cancel hT, map_one, mul_one,
    mul_assoc eps, ← Algebra.commutes r]

private lemma ps_invT_cancel_right {T : ℝ} (hT : T ≠ 0) (r : ℝ) (eps X : A) :
    algebraMap ℝ A (1 / T) * (algebraMap ℝ A r * (eps * algebraMap ℝ A T * X)) =
      eps * (algebraMap ℝ A r * X) := by
  rw [← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) (algebraMap ℝ A r),
    mul_assoc (algebraMap ℝ A r), ← mul_assoc (algebraMap ℝ A (1 / T)),
    ← mul_assoc (algebraMap ℝ A (1 / T)), Algebra.commutes (1 / T) eps,
    mul_assoc eps (algebraMap ℝ A (1 / T)), ← map_mul, one_div_mul_cancel hT, map_one, mul_one,
    ← mul_assoc (algebraMap ℝ A r) eps, Algebra.commutes r eps, mul_assoc eps]

private lemma ps_driving_potential_identity {T : ℝ} (hT : T ≠ 0) (dHi hmg : ℝ) (dfH dfg : ι → ℝ)
    (eps dotBar : A) (bar : ι → A) :
    algebraMap ℝ A (1 / T) * (((eps * algebraMap ℝ A T * dotBar -
          ∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (dfg j)) *
            algebraMap ℝ A dHi) + algebraMap ℝ A hmg *
            ∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (dfH j)) =
      eps * (algebraMap ℝ A dHi * (dotBar - ∑ j : ι, algebraMap ℝ A (dfg j) * bar j) +
        algebraMap ℝ A hmg * ∑ j : ι, algebraMap ℝ A (dfH j) * bar j) := by
  rw [sum_alg_mul_bar, sum_alg_mul_bar, ← mul_sub, mul_add,
    ps_invT_cancel_left hT, ps_invT_cancel_right hT, ← mul_add]

private lemma factorized_ps_second_var_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (C : ι → ι → ℝ) (hC : ∀ j k : ι, C j k = C k j) (D : ι → ℝ) (T : ℝ) (eps p : A)
    (bar : ι → A) (hbar : ∀ j : ι, bar j ∈ 𝒜 1) :
    p * (-0 + ∑ j : ι, ((∑ k : ι, (eps * algebraMap ℝ A T * bar k) *
        algebraMap ℝ A (C j k)) * bar j + algebraMap ℝ A (D j) * 0)) = 0 := by
  simp only [mul_zero, add_zero, neg_zero, zero_add, Finset.sum_mul]
  rw [sum_odd_hessian_second_var_eq_zero C hC (eps * algebraMap ℝ A T) bar hbar, mul_zero]

private lemma ps1_hat_term (η hHat T : ℝ) (eps X : A) :
    (eps * X) * algebraMap ℝ A η - algebraMap ℝ A (2 * T * hHat) * (eps * X) =
      eps * (algebraMap ℝ A (η - 2 * T * hHat) * X) := by
  rw [mul_assoc eps, ← Algebra.commutes η X, ← mul_assoc (algebraMap ℝ A (2 * T * hHat)) eps X,
    Algebra.commutes (2 * T * hHat) eps, mul_assoc eps, ← mul_sub, ← sub_mul, map_sub]

private lemma ps1_adjoint_per_coord {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    {T hDoti dHi gi hHat_i ψd : ℝ} (hT : T ≠ 0) (dfH dfg : ι → ℝ) (eps dbar bar_i : A)
    (bar : ι → A) (heps : eps ∈ 𝒜 1) (hbar_i : bar_i ∈ 𝒜 1) (hbar : ∀ j : ι, bar j ∈ 𝒜 1) :
    (eps * (dbar - ∑ j : ι, algebraMap ℝ A (dfg j) * bar j)) *
        algebraMap ℝ A (hDoti - (-dHi + gi)) +
      algebraMap ℝ A hHat_i * (eps * algebraMap ℝ A T * dbar -
        ∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (-dfH j + dfg j)) -
      algebraMap ℝ A (2 * T * hHat_i) * (eps * (dbar - ∑ j : ι, algebraMap ℝ A (dfg j) * bar j)) +
      algebraMap ℝ A (1 / T) * (((∑ j : ι, (eps * algebraMap ℝ A T * bar j) *
          algebraMap ℝ A (dfg j)) * algebraMap ℝ A dHi) + algebraMap ℝ A gi *
          ∑ j : ι, (eps * algebraMap ℝ A T * bar j) * algebraMap ℝ A (dfH j)) -
      bar_i * (eps * algebraMap ℝ A ψd) -
      ∑ j : ι, (algebraMap ℝ A (dfH j + dfg j) * bar j) *
        (eps * algebraMap ℝ A (hDoti - gi - T * hHat_i)) =
    eps * (dbar * algebraMap ℝ A (hDoti - (-dHi + gi) - T * hHat_i) +
        bar_i * algebraMap ℝ A ψd) +
      eps * (algebraMap ℝ A hDoti * ∑ j : ι, algebraMap ℝ A (dfH j) * bar j) := by
  let XH : A := ∑ j : ι, algebraMap ℝ A (dfH j) * bar j
  let Xg : A := ∑ j : ι, algebraMap ℝ A (dfg j) * bar j
  have hmem : ∀ f : ι → ℝ, ∑ j : ι, algebraMap ℝ A (f j) * bar j ∈ 𝒜 1 := fun f ↦
    Submodule.sum_mem _ fun j _ ↦ by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (hbar j)
  have hodd : XH + Xg ∈ 𝒜 1 := Submodule.add_mem _ (hmem dfH) (hmem dfg)
  have h5 : -(∑ j : ι, (algebraMap ℝ A (dfH j + dfg j) * bar j) *
      (eps * algebraMap ℝ A (hDoti - gi - T * hHat_i))) =
      eps * (algebraMap ℝ A (hDoti - gi - T * hHat_i) * (XH + Xg)) := by
    rw [← Finset.sum_mul, show (∑ j : ι, algebraMap ℝ A (dfH j + dfg j) * bar j) = XH + Xg by
      simp [XH, Xg, map_add, add_mul, Finset.sum_add_distrib], ← mul_assoc _ eps,
      odd_mul_odd_comm hodd heps, neg_mul, neg_neg, mul_assoc eps,
      ← Algebra.commutes (hDoti - gi - T * hHat_i), ← mul_assoc eps]
  have h4 : -(bar_i * (eps * algebraMap ℝ A ψd)) = eps * (bar_i * algebraMap ℝ A ψd) := by
    rw [← mul_assoc, odd_mul_odd_comm hbar_i heps, neg_mul, neg_neg, mul_assoc]
  rw [show ∀ a b c d e f : A, a + b - c + d - e - f = (a - c) + b + d + -e + -f by intros; abel,
    ps1_hat_term (hDoti - (-dHi + gi)) hHat_i T eps (dbar - Xg),
    ps_hHat_dNoise_identity T hHat_i dfH dfg eps dbar bar, sum_alg_mul_bar, sum_alg_mul_bar,
    mul_add, ps_invT_cancel_left hT, ps_invT_cancel_right hT, ← mul_add, h4, h5]
  simp only [← mul_add]; congr 1
  rw [← Algebra.commutes (hDoti - (-dHi + gi) - T * hHat_i) dbar]
  simp only [XH, Xg, map_add, map_sub, map_neg, map_mul, map_ofNat]
  noncomm_ring

omit [Algebra ℝ A] in
private lemma sum_adjoint_ps1_rearrange {B ψd cross : ι → A} (psiBar ψ dψ : ι → A)
    (K D : ι → ι → A) (hK : (∑ i : ι, ∑ j : ι, psiBar i * (K i j * ψ j)) = 0)
    (hD : (∑ i : ι, psiBar i * ∑ j : ι, D i j * dψ j) = ∑ i : ι, cross i) :
    (∑ i : ι, (B i - psiBar i * (ψd i + ∑ j : ι, (K i j * ψ j + D i j * dψ j)))) =
      ∑ i : ι, (B i - psiBar i * ψd i - cross i) := by
  have hpi : ∀ i : ι, psiBar i * (ψd i + ∑ j : ι, (K i j * ψ j + D i j * dψ j)) =
      psiBar i * ψd i + (∑ j : ι, psiBar i * (K i j * ψ j)) +
        psiBar i * ∑ j : ι, D i j * dψ j := fun i ↦ by
    rw [Finset.sum_add_distrib, mul_add, mul_add, Finset.mul_sum]; abel
  simp_rw [hpi, show ∀ a b c d : A, a - (b + c + d) = (a - b) - c - d by intros; abel,
    Finset.sum_sub_distrib, hK, hD, sub_zero]

end PrivateSuperalgebraHelpers

/-! ### 1. Forward, adjoint, and time-reversed adjoint Langevin noises -/

section Noises
variable {ι : Type*} [DecidableEq ι]

/-- Forward Langevin noise functional $\eta_i[h](t) = \dot{h}_i(t) - f_i[h(t)]$ where
$f_i[h] = -\partial_i \mathcal{H}[h] + g_i[h]$ (Eq. 5). -/
noncomputable def forwardNoise (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ)
    (t : ℝ) (i : ι) : ℝ := hDot t i - langevinDrift H g (h t) i
/-- Function-level unfolding of `forwardNoise`. -/
theorem forwardNoise_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    forwardNoise H g = fun h hDot t i ↦ hDot t i - langevinDrift H g (h t) i := (rfl)
@[simp, grind =] theorem forwardNoise_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    forwardNoise H g h hDot t i = hDot t i - langevinDrift H g (h t) i := (rfl)

/-- Adjoint Langevin noise functional
$\tilde{\eta}_i[h](t) = \dot{h}_i(t) + \partial_i \mathcal{H}[h(t)] + g_i[h(t)]$ (Eq. 10). -/
noncomputable def adjointNoise (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ)
    (t : ℝ) (i : ι) : ℝ := hDot t i + coordPartial i H (h t) + g (h t) i
/-- Function-level unfolding of `adjointNoise`. -/
theorem adjointNoise_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    adjointNoise H g = fun h hDot t i ↦ hDot t i + coordPartial i H (h t) + g (h t) i := (rfl)
@[simp, grind =] theorem adjointNoise_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    adjointNoise H g h hDot t i = hDot t i + coordPartial i H (h t) + g (h t) i := (rfl)

/-- Time-reversed adjoint Langevin noise functional
$\bar{\eta}_i[h](t) = -\dot{h}_i(t) + \partial_i \mathcal{H}[h(t)] + g_i[h(t)]$ (Eq. 20). -/
noncomputable def revAdjointNoise (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h hDot : ℝ → ι → ℝ)
    (t : ℝ) (i : ι) : ℝ := -hDot t i + coordPartial i H (h t) + g (h t) i
/-- Function-level unfolding of `revAdjointNoise`. -/
theorem revAdjointNoise_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    revAdjointNoise H g = fun h hDot t i ↦ -hDot t i + coordPartial i H (h t) + g (h t) i := (rfl)
@[simp, grind =] theorem revAdjointNoise_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    revAdjointNoise H g h hDot t i = -hDot t i + coordPartial i H (h t) + g (h t) i := (rfl)

/-- Symmetric combination $\frac{1}{2}(\eta_i[h](t) + \bar{\eta}_i[h](t)) =
\partial_i \mathcal{H}[h(t)]$. -/
theorem forwardNoise_add_revAdjointNoise_div_two (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    (forwardNoise H g h hDot t i + revAdjointNoise H g h hDot t i) / 2 =
      coordPartial i H (h t) := by
  simp only [forwardNoise_apply, revAdjointNoise_apply, langevinDrift_apply]; ring

/-- Antisymmetric combination $\frac{1}{2}(\eta_i[h](t) - \bar{\eta}_i[h](t)) =
\dot{h}_i(t) - g_i[h(t)]$. -/
theorem forwardNoise_sub_revAdjointNoise_div_two (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    (forwardNoise H g h hDot t i - revAdjointNoise H g h hDot t i) / 2 =
      hDot t i - g (h t) i := by
  simp only [forwardNoise_apply, revAdjointNoise_apply, langevinDrift_apply]; ring

/-- Difference between the forward and adjoint noises:
$\eta_i[h](t) - \tilde{\eta}_i[h](t) = -2 g_i[h(t)]$. -/
theorem forwardNoise_sub_adjointNoise (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h hDot : ℝ → ι → ℝ) (t : ℝ) (i : ι) :
    forwardNoise H g h hDot t i - adjointNoise H g h hDot t i = -2 * g (h t) i := by
  simp only [forwardNoise_apply, adjointNoise_apply, langevinDrift_apply]; ring

end Noises

/-! ### 2. Fréchet derivative operators on Grassmann fields -/

section FrechetOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A]

/-- Forward Fréchet derivative operator
$(\eta_i'[h]\Psi)(t) = \dot{\Psi}_i(t) - \sum_j \partial_j f_i[h(t)]\,\Psi_j(t)$ (Footnote 1). -/
noncomputable def forwardFrechetOp (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ)
    (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) : A :=
  ψDot t i - ∑ j : ι, coordPartial j (fun y ↦ langevinDrift H g y i) (h t) • ψ t j
/-- Function-level unfolding of `forwardFrechetOp`. -/
theorem forwardFrechetOp_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    forwardFrechetOp (A := A) H g = fun h ψ ψDot t i ↦
      ψDot t i - ∑ j : ι, coordPartial j (fun y ↦ langevinDrift H g y i) (h t) • ψ t j := (rfl)
@[simp, grind =] theorem forwardFrechetOp_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    forwardFrechetOp H g h ψ ψDot t i =
      ψDot t i - ∑ j : ι, coordPartial j (fun y ↦ langevinDrift H g y i) (h t) • ψ t j := (rfl)

/-- Adjoint-transpose Fréchet derivative operator $(\tilde{\eta}_i'^\dagger\Psi)(t) =
\dot{\Psi}_i(t) + \sum_j (\partial_i\partial_j\mathcal{H}[h(t)] +
\partial_i g_j[h(t)])\,\Psi_j(t)$ (Footnote 2). -/
noncomputable def adjointTransposeFrechetOp (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) : A := ψDot t i + ∑ j : ι,
  (coordPartial i (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) • ψ t j
/-- Function-level unfolding of `adjointTransposeFrechetOp`. -/
theorem adjointTransposeFrechetOp_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    adjointTransposeFrechetOp (A := A) H g = fun h ψ ψDot t i ↦ ψDot t i + ∑ j : ι,
      (coordPartial i (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) •
        ψ t j := (rfl)
@[simp, grind =] theorem adjointTransposeFrechetOp_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    adjointTransposeFrechetOp H g h ψ ψDot t i = ψDot t i + ∑ j : ι,
      (coordPartial i (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) •
        ψ t j := (rfl)

/-- Time-reversed adjoint Fréchet derivative operator $(\bar{\eta}_i'\bar{\Psi})(t) =
-\dot{\bar{\Psi}}_i(t) + \sum_j (\partial_j\partial_i\mathcal{H}[h(t)] +
\partial_j g_i[h(t)])\,\bar{\Psi}_j(t)$ (Eq. 19). -/
noncomputable def revAdjointFrechetOp (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (psiBar psiBarDot : ℝ → ι → A) (t : ℝ) (i : ι) : A := -psiBarDot t i +
  ∑ j : ι, (coordPartial j (coordPartial i H) (h t) +
    coordPartial j (fun y ↦ g y i) (h t)) • psiBar t j
/-- Function-level unfolding of `revAdjointFrechetOp`. -/
theorem revAdjointFrechetOp_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) :
    revAdjointFrechetOp (A := A) H g = fun h psiBar psiBarDot t i ↦ -psiBarDot t i + ∑ j : ι,
      (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t)) •
        psiBar t j := (rfl)
@[simp, grind =] theorem revAdjointFrechetOp_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (psiBar psiBarDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    revAdjointFrechetOp H g h psiBar psiBarDot t i = -psiBarDot t i + ∑ j : ι,
      (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t)) •
        psiBar t j := (rfl)

private lemma revAdjointFrechetOp_eq_neg_add_sums (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (h : ℝ → ι → ℝ) (psiBar psiBarDot : ℝ → ι → A) (t : ℝ) (i : ι) :
    revAdjointFrechetOp H g h psiBar psiBarDot t i = -psiBarDot t i +
      (∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)) * psiBar t j) +
      (∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t)) * psiBar t j) := by
  simp [revAdjointFrechetOp_apply, Algebra.smul_def, add_mul, Finset.sum_add_distrib, add_assoc]

/-- Expansion of `forwardFrechetOp` in terms of the Hessian of $\mathcal{H}$ and the Jacobian of
$g$ when $\partial_i\mathcal{H}$ and $g_i$ are differentiable along each coordinate at $h(t)$. -/
theorem forwardFrechetOp_eq_hessian_sub_driving {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
    {h : ℝ → ι → ℝ} (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι)
    (hH : ∀ j : ι, DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg : ∀ j : ι, DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update (h t) j u) i) (h t j)) :
    forwardFrechetOp H g h ψ ψDot t i = ψDot t i -
      ∑ j : ι, (-coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t)) •
        ψ t j := by
  rw [forwardFrechetOp_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [coordPartial_langevinDrift H g (h t) i j (hH j) (hg j)]

/-- In the reversible limit $g = 0$, under Schwarz symmetry
$\partial_i\partial_j\mathcal{H}[h(t)] = \partial_j\partial_i\mathcal{H}[h(t)]$, the
adjoint-transpose Fréchet operator coincides with the forward Fréchet operator. -/
theorem adjointTransposeFrechetOp_zero_driving_eq_forwardFrechetOp {H : (ι → ℝ) → ℝ}
    {h : ℝ → ι → ℝ} (ψ ψDot : ℝ → ι → A) (t : ℝ) (i : ι)
    (hSchwarz : ∀ j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t)) :
    adjointTransposeFrechetOp H 0 h ψ ψDot t i = forwardFrechetOp H 0 h ψ ψDot t i := by
  rw [adjointTransposeFrechetOp_apply, forwardFrechetOp_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun y ↦ langevinDrift H 0 y i) = fun y ↦ -coordPartial i H y from
    funext fun y ↦ by simp [langevinDrift_apply],
    coordPartial_neg_at, neg_smul, neg_neg, hSchwarz j]; simp [coordPartial_const]

/-- Grassmann transpose identity $\sum_i \bar{\Psi}_i \tilde{\eta}_i'^\dagger\Psi =
-\sum_i \Psi_i \bar{\eta}_i'\bar{\Psi} +
\sum_i (\bar{\Psi}_i \dot{\Psi}_i + \dot{\bar{\Psi}}_i \Psi_i)$ relating the quadratic fermion
terms of $S_{\mathrm{SUSY}}^\dagger$ and $\mathbb{S}_{\mathrm{SUSY}}^\dagger$ (Eq. 19). -/
theorem sum_psiBar_adjointTransposeFrechetOp_eq_neg_sum_psi_revAdjointFrechetOp
    {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (h : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (t : ℝ)
    (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hpsiBarDot : ∀ i : ι, psiBarDot t i ∈ 𝒜 1) :
    ∑ i : ι, psiBar t i * adjointTransposeFrechetOp H g h ψ ψDot t i =
      -(∑ i : ι, ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) +
        ∑ i : ι, (psiBar t i * ψDot t i + psiBarDot t i * ψ t i) := by
  let M : ι → ι → ℝ := fun i j ↦
    coordPartial i (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)
  have hL : ∑ i : ι, psiBar t i * adjointTransposeFrechetOp H g h ψ ψDot t i =
      (∑ i : ι, psiBar t i * ψDot t i) + ∑ i : ι, psiBar t i * ∑ j : ι, M i j • ψ t j := by
    simp_rw [adjointTransposeFrechetOp_apply, mul_add, Finset.sum_add_distrib, M]
  have hR : ∑ i : ι, ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i =
      (∑ i : ι, psiBarDot t i * ψ t i) + ∑ i : ι, ψ t i * ∑ j : ι, M j i • psiBar t j := by
    simp_rw [revAdjointFrechetOp_apply, mul_add, Finset.sum_add_distrib, M, mul_neg]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [odd_mul_odd_comm (hψ i) (hpsiBarDot i), neg_neg]
  rw [hL, hR, sum_transpose_odd_eq_neg M (ψ t) (psiBar t) hψ hpsiBar, Finset.sum_add_distrib]
  abel

end FrechetOperators

/-! ### 3. MSRJD and Onsager–Machlup Lagrangians and Actions -/

section LagrangiansAndActions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section RingLagrangians
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Standard MSRJD supersymmetric Lagrangian $\mathcal{L}_{\mathrm{SUSY}}(t) =
\sum_i \{\hat{h}_i\eta_i[h] - T\hat{h}_i^2 - \bar{\Psi}_i \eta_i'[h]\Psi\}$ (Eq. 7). -/
noncomputable def susyLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2) -
    psiBar t i * forwardFrechetOp H g h ψ ψDot t i)
/-- Function-level unfolding of `susyLagrangian`. -/
theorem susyLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    susyLagrangian (A := A) H g T = fun h hDot hHat ψ ψDot psiBar t ↦ ∑ i : ι,
      (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2) -
        psiBar t i * forwardFrechetOp H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem susyLagrangian_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    susyLagrangian H g T h hDot hHat ψ ψDot psiBar t = ∑ i : ι,
      (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2) -
        psiBar t i * forwardFrechetOp H g h ψ ψDot t i) := (rfl)

/-- Adjoint supersymmetric Lagrangian
$\mathcal{L}_{\mathrm{SUSY}}^\dagger(t) = \sum_i \{\hat{h}_i\eta_i - T\hat{h}_i^2 +
\frac{1}{T}g_i\partial_i\mathcal{H} - \bar{\Psi}_i \tilde{\eta}_i'^\dagger\Psi\}$ (Eq. 9). -/
noncomputable def adjointSusyLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
    (1 / T) * g (h t) i * coordPartial i H (h t)) -
    psiBar t i * adjointTransposeFrechetOp H g h ψ ψDot t i)
/-- Function-level unfolding of `adjointSusyLagrangian`. -/
theorem adjointSusyLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    adjointSusyLagrangian (A := A) H g T = fun h hDot hHat ψ ψDot psiBar t ↦ ∑ i : ι,
      (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
        (1 / T) * g (h t) i * coordPartial i H (h t)) -
        psiBar t i * adjointTransposeFrechetOp H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem adjointSusyLagrangian_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t = ∑ i : ι,
      (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 +
        (1 / T) * g (h t) i * coordPartial i H (h t)) -
        psiBar t i * adjointTransposeFrechetOp H g h ψ ψDot t i) := (rfl)

/-- In the reversible limit $g = 0$, under Schwarz symmetry
$\partial_i\partial_j\mathcal{H}[h(t)] = \partial_j\partial_i\mathcal{H}[h(t)]$,
$\mathcal{L}_{\mathrm{SUSY}} = \mathcal{L}_{\mathrm{SUSY}}^\dagger$. -/
theorem reversible_susyLagrangian_eq_adjoint {H : (ι → ℝ) → ℝ} (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ)
    (hSchwarz : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t)) :
    susyLagrangian H 0 T h hDot hHat ψ ψDot psiBar t =
      adjointSusyLagrangian H 0 T h hDot hHat ψ ψDot psiBar t := by
  simp only [susyLagrangian_apply, adjointSusyLagrangian_apply, Pi.zero_apply,
    mul_zero, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [adjointTransposeFrechetOp_zero_driving_eq_forwardFrechetOp ψ ψDot t i (hSchwarz i)]

/-- Boundary-shifted adjoint supersymmetric Lagrangian $\mathbb{L}_{\mathrm{SUSY}}^\dagger(t) =
\sum_i \{\hat{h}_i\eta_i - T\hat{h}_i^2 - \frac{1}{T}(\dot{h}_i - g_i)\partial_i\mathcal{H} +
\Psi_i \bar{\eta}_i'\bar{\Psi}\}$ (Eq. 19). -/
noncomputable def factorizedAdjointSusyLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
    (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t)) +
    ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i)
/-- Function-level unfolding of `factorizedAdjointSusyLagrangian`. -/
theorem factorizedAdjointSusyLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    factorizedAdjointSusyLagrangian (A := A) H g T = fun h hDot hHat ψ psiBar psiBarDot t ↦
      ∑ i : ι, (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
        (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t)) +
        ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) := (rfl)
@[simp, grind =] theorem factorizedAdjointSusyLagrangian_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t = ∑ i : ι,
      (algebraMap ℝ A (hHat t i * forwardNoise H g h hDot t i - T * hHat t i ^ 2 -
        (1 / T) * (hDot t i - g (h t) i) * coordPartial i H (h t)) +
        ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) := (rfl)

/-- Factorized rewriting of $\mathbb{L}_{\mathrm{SUSY}}^\dagger$ (Eq. 21):
$\mathbb{L}_{\mathrm{SUSY}}^\dagger =
\sum_i \{-\frac{1}{T}(\frac{\eta_i - \bar{\eta}_i}{2} - T\hat{h}_i)
(\frac{\eta_i + \bar{\eta}_i}{2} - T\hat{h}_i) + \Psi_i \bar{\eta}_i'\bar{\Psi}\}$
for $T \neq 0$. -/
theorem factorizedAdjointSusyLagrangian_eq_product_form (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    {T : ℝ} (hT : T ≠ 0) (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t =
      ∑ i : ι, (algebraMap ℝ A (-(1 / T) *
        ((forwardNoise H g h hDot t i - revAdjointNoise H g h hDot t i) / 2 - T * hHat t i) *
        ((forwardNoise H g h hDot t i + revAdjointNoise H g h hDot t i) / 2 - T * hHat t i)) +
        ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) := by
  simp only [factorizedAdjointSusyLagrangian_apply, forwardNoise_apply, revAdjointNoise_apply,
    langevinDrift_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 2; field_simp [hT]; ring

/-- Onsager–Machlup supersymmetric Lagrangian $\mathcal{L}_{\mathrm{OM}}(t) =
\sum_i \{\frac{\eta_i[h]^2}{4T} - \bar{\Psi}_i \eta_i'[h]\Psi\}$. -/
noncomputable def onsagerMachlupLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (forwardNoise H g h hDot t i ^ 2 / (4 * T)) -
    psiBar t i * forwardFrechetOp H g h ψ ψDot t i)
/-- Function-level unfolding of `onsagerMachlupLagrangian`. -/
theorem onsagerMachlupLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    onsagerMachlupLagrangian (A := A) H g T = fun h hDot ψ ψDot psiBar t ↦ ∑ i : ι,
      (algebraMap ℝ A (forwardNoise H g h hDot t i ^ 2 / (4 * T)) -
        psiBar t i * forwardFrechetOp H g h ψ ψDot t i) := (rfl)
@[simp, grind =] theorem onsagerMachlupLagrangian_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    onsagerMachlupLagrangian H g T h hDot ψ ψDot psiBar t = ∑ i : ι,
      (algebraMap ℝ A (forwardNoise H g h hDot t i ^ 2 / (4 * T)) -
        psiBar t i * forwardFrechetOp H g h ψ ψDot t i) := (rfl)

/-- Adjoint Onsager–Machlup supersymmetric Lagrangian $\mathbb{L}_{\mathrm{OM}}^\dagger(t) =
\sum_i \{\frac{\bar{\eta}_i[h]^2}{4T} + \Psi_i \bar{\eta}_i'[h]\bar{\Psi}\}$. -/
noncomputable def factorizedAdjointOnsagerMachlupLagrangian (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (revAdjointNoise H g h hDot t i ^ 2 / (4 * T)) +
    ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i)
/-- Function-level unfolding of `factorizedAdjointOnsagerMachlupLagrangian`. -/
theorem factorizedAdjointOnsagerMachlupLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) :
    factorizedAdjointOnsagerMachlupLagrangian (A := A) H g T = fun h hDot ψ psiBar psiBarDot t ↦
      ∑ i : ι, (algebraMap ℝ A (revAdjointNoise H g h hDot t i ^ 2 / (4 * T)) +
        ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) := (rfl)
@[simp, grind =] theorem factorizedAdjointOnsagerMachlupLagrangian_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointOnsagerMachlupLagrangian H g T h hDot ψ psiBar psiBarDot t = ∑ i : ι,
      (algebraMap ℝ A (revAdjointNoise H g h hDot t i ^ 2 / (4 * T)) +
        ψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i) := (rfl)

/-- Evaluating $\mathcal{L}_{\mathrm{SUSY}}$ at the optimal response field
$\hat{h}_i^{\mathrm{opt}} = \frac{1}{2T}\eta_i[h]$ yields $\mathcal{L}_{\mathrm{OM}}$ for
$T \neq 0$. -/
theorem susyLagrangian_optimal_response (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ}
    (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (t : ℝ) :
    susyLagrangian H g T h hDot (fun s i ↦ forwardNoise H g h hDot s i / (2 * T))
        ψ ψDot psiBar t = onsagerMachlupLagrangian H g T h hDot ψ ψDot psiBar t := by
  simp only [susyLagrangian_apply, onsagerMachlupLagrangian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 2; field_simp [hT]; ring

/-- Evaluating $\mathbb{L}_{\mathrm{SUSY}}^\dagger$ at $\hat{h}_i^{\mathrm{opt}} =
\frac{1}{2T}\eta_i[h]$ yields $\mathbb{L}_{\mathrm{OM}}^\dagger$ for $T \neq 0$. -/
theorem factorizedAdjointSusyLagrangian_optimal_response (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    {T : ℝ} (hT : T ≠ 0) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointSusyLagrangian H g T h hDot
        (fun s i ↦ forwardNoise H g h hDot s i / (2 * T)) ψ psiBar psiBarDot t =
      factorizedAdjointOnsagerMachlupLagrangian H g T h hDot ψ psiBar psiBarDot t := by
  rw [factorizedAdjointSusyLagrangian_eq_product_form H g hT]
  simp only [factorizedAdjointOnsagerMachlupLagrangian_apply, forwardNoise_apply,
    revAdjointNoise_apply, langevinDrift_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 2; field_simp [hT]; ring

end RingLagrangians

section NormedActions
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Standard MSRJD supersymmetric action
$S_{\mathrm{SUSY}} = \int_0^{t_f} \mathcal{L}_{\mathrm{SUSY}}(t)\,dt$ (Eq. 7). -/
noncomputable def susyAction (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) : A :=
  ∫ t in (0 : ℝ)..tf, susyLagrangian H g T h hDot hHat ψ ψDot psiBar t
/-- Function-level unfolding of `susyAction`. -/
theorem susyAction_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) :
    susyAction (A := A) H g T tf = fun h hDot hHat ψ ψDot psiBar ↦
      ∫ t in (0 : ℝ)..tf, susyLagrangian H g T h hDot hHat ψ ψDot psiBar t := (rfl)
@[simp, grind =] theorem susyAction_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) :
    susyAction H g T tf h hDot hHat ψ ψDot psiBar =
      ∫ t in (0 : ℝ)..tf, susyLagrangian H g T h hDot hHat ψ ψDot psiBar t := (rfl)

/-- Adjoint supersymmetric action
$S_{\mathrm{SUSY}}^\dagger = \int_0^{t_f} \mathcal{L}_{\mathrm{SUSY}}^\dagger(t)\,dt$ (Eq. 9). -/
noncomputable def adjointSusyAction (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) : A :=
  ∫ t in (0 : ℝ)..tf, adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t
/-- Function-level unfolding of `adjointSusyAction`. -/
theorem adjointSusyAction_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) :
    adjointSusyAction (A := A) H g T tf = fun h hDot hHat ψ ψDot psiBar ↦
      ∫ t in (0 : ℝ)..tf, adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t := (rfl)
@[simp, grind =] theorem adjointSusyAction_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T tf : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) :
    adjointSusyAction H g T tf h hDot hHat ψ ψDot psiBar =
      ∫ t in (0 : ℝ)..tf, adjointSusyLagrangian H g T h hDot hHat ψ ψDot psiBar t := (rfl)

/-- Boundary-shifted adjoint supersymmetric action $\mathbb{S}_{\mathrm{SUSY}}^\dagger =
\int_0^{t_f} \mathbb{L}_{\mathrm{SUSY}}^\dagger(t)\,dt$ (Eq. 19). -/
noncomputable def factorizedAdjointSusyAction (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T tf : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) : A :=
  ∫ t in (0 : ℝ)..tf, factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t
/-- Function-level unfolding of `factorizedAdjointSusyAction`. -/
theorem factorizedAdjointSusyAction_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) :
    factorizedAdjointSusyAction (A := A) H g T tf = fun h hDot hHat ψ psiBar psiBarDot ↦
      ∫ t in (0 : ℝ)..tf,
        factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t := (rfl)
@[simp, grind =] theorem factorizedAdjointSusyAction_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) :
    factorizedAdjointSusyAction H g T tf h hDot hHat ψ psiBar psiBarDot =
      ∫ t in (0 : ℝ)..tf,
        factorizedAdjointSusyLagrangian H g T h hDot hHat ψ psiBar psiBarDot t := (rfl)

end NormedActions

/-- Grassmann-free MSRJD Lagrangian $\mathcal{L}_{\mathrm{MSR}}(t) =
\sum_i \{\hat{h}_i\eta_i[h] - T\hat{h}_i^2 + \frac{1}{2}\partial_i f_i[h]\}$ (Eq. 22). -/
noncomputable def msrLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (t : ℝ) : ℝ := ∑ i : ι, (hHat t i * forwardNoise H g h hDot t i -
  T * hHat t i ^ 2 + (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H g y i) (h t))
/-- Function-level unfolding of `msrLagrangian`. -/
theorem msrLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    msrLagrangian H g T = fun h hDot hHat t ↦ ∑ i : ι, (hHat t i * forwardNoise H g h hDot t i -
      T * hHat t i ^ 2 + (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H g y i) (h t)) :=
  (rfl)
@[simp, grind =] theorem msrLagrangian_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (t : ℝ) :
    msrLagrangian H g T h hDot hHat t = ∑ i : ι, (hHat t i * forwardNoise H g h hDot t i -
      T * hHat t i ^ 2 + (1 / 2 : ℝ) * coordPartial i (fun y ↦ langevinDrift H g y i) (h t)) :=
  (rfl)

/-- Grassmann-free MSRJD action
$S_{\mathrm{MSR}} = \int_0^{t_f} \mathcal{L}_{\mathrm{MSR}}(t)\,dt$ (Eq. 22). -/
noncomputable def msrAction (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) : ℝ := ∫ t in (0 : ℝ)..tf, msrLagrangian H g T h hDot hHat t
/-- Function-level unfolding of `msrAction`. -/
theorem msrAction_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ) :
    msrAction H g T tf = fun h hDot hHat ↦
      ∫ t in (0 : ℝ)..tf, msrLagrangian H g T h hDot hHat t := (rfl)
@[simp, grind =] theorem msrAction_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T tf : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) :
    msrAction H g T tf h hDot hHat =
      ∫ t in (0 : ℝ)..tf, msrLagrangian H g T h hDot hHat t := (rfl)

end LagrangiansAndActions

/-! ### 4. Jacobian trace equivalence and discrete Stratonovich determinant -/

section JacobianDeterminant

/-- Trace of the drift Jacobian $\mathrm{tr}\,f'[x] = \sum_i \partial_i f_i[x]$ (Eq. 11). -/
noncomputable def jacobianTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, coordPartial i (fun y ↦ langevinDrift H g y i) x
/-- Function-level unfolding of `jacobianTrace`. -/
theorem jacobianTrace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) :
    jacobianTrace H g = fun x ↦ ∑ i : ι, coordPartial i (fun y ↦ langevinDrift H g y i) x := (rfl)
@[simp, grind =] theorem jacobianTrace_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    jacobianTrace H g x = ∑ i : ι, coordPartial i (fun y ↦ langevinDrift H g y i) x := (rfl)

/-- Under `StationaryDivergenceCondition H g T x`, the Stratonovich Jacobian exponent
$-\frac{1}{2}\sum_i \partial_i f_i[x]$ equals the adjoint effective Jacobian exponent
$-\frac{1}{T}\sum_i g_i[x]\,\partial_i\mathcal{H}[x] +
\frac{1}{2}\sum_i (\partial_i(\partial_i\mathcal{H})[x] + \partial_i g_i[x])$ (Eq. 11). -/
theorem jacobianExponent_eq_adjoint_effective_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} {x : ι → ℝ}
    (hstat : StationaryDivergenceCondition H g T x)
    (hH : ∀ i : ι, DifferentiableAt ℝ (fun u : ℝ ↦ coordPartial i H (Function.update x i u))
      (x i))
    (hg : ∀ i : ι, DifferentiableAt ℝ (fun u : ℝ ↦ g (Function.update x i u) i) (x i)) :
    -(1 / 2 : ℝ) * jacobianTrace H g x = -(1 / T) * (∑ i : ι, g x i * coordPartial i H x) +
      (1 / 2 : ℝ) * ∑ i : ι,
        (coordPartial i (coordPartial i H) x + coordPartial i (fun y ↦ g y i) x) := by
  have htr : jacobianTrace H g x = -(∑ i : ι, coordPartial i (coordPartial i H) x) +
      ∑ i : ι, coordPartial i (fun y ↦ g y i) x := by
    rw [jacobianTrace_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coordPartial_langevinDrift H g x i i (hH i) (hg i)]
  rw [htr, Finset.sum_add_distrib, (stationaryDivergenceCondition_iff H g T x).mp hstat]; ring

/-- Time-discretized Stratonovich Grassmann operator matrix
$M_{(k', i), (k, j)} = \delta_{ij}(\delta_{k',k} - \delta_{k',k+1}) -
\Delta t\,J_{k',i,j}\frac{\delta_{k',k} + \delta_{k',k+1}}{2}$ on `Fin N × ι` (Footnote 4). -/
noncomputable def stratonovichGrassmannMatrix {N : ℕ} {ι : Type*} [DecidableEq ι] (dt : ℝ)
    (J : Fin N → Matrix ι ι ℝ) : Matrix (Fin N × ι) (Fin N × ι) ℝ := fun p q ↦
  if p.1 = q.1 then (if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
  else if p.1.val = q.1.val + 1 then -(if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
  else 0
/-- Function-level unfolding of `stratonovichGrassmannMatrix`. -/
theorem stratonovichGrassmannMatrix_def {N : ℕ} {ι : Type*} [DecidableEq ι] (dt : ℝ)
    (J : Fin N → Matrix ι ι ℝ) : stratonovichGrassmannMatrix dt J = fun p q ↦
  if p.1 = q.1 then (if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
  else if p.1.val = q.1.val + 1 then -(if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
  else 0 := (rfl)
@[simp, grind =] theorem stratonovichGrassmannMatrix_apply {N : ℕ} {ι : Type*} [DecidableEq ι]
    (dt : ℝ) (J : Fin N → Matrix ι ι ℝ) (p q : Fin N × ι) :
    stratonovichGrassmannMatrix dt J p q =
      if p.1 = q.1 then (if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
      else if p.1.val = q.1.val + 1 then -(if p.2 = q.2 then 1 else 0) - (dt / 2) * J p.1 p.2 q.2
      else 0 := (rfl)

/-- Causal lower-triangular block structure of `stratonovichGrassmannMatrix` with respect to
the dual time index `OrderDual.toDual ∘ Prod.fst`. -/
theorem stratonovichGrassmannMatrix_blockTriangular {N : ℕ} {ι : Type*} [DecidableEq ι] (dt : ℝ)
    (J : Fin N → Matrix ι ι ℝ) :
    (stratonovichGrassmannMatrix dt J).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
  intro p q hpq
  have hlt : p.1.val < q.1.val := hpq
  have hne1 : p.1 ≠ q.1 := fun h ↦ Nat.ne_of_lt hpq (congr_arg Fin.val h)
  simp [stratonovichGrassmannMatrix_apply, hne1, show p.1.val ≠ q.1.val + 1 by omega]

/-- Exact determinant of the Stratonovich Grassmann discretization matrix:
$\det M = \prod_{k : \mathrm{Fin}\,N} \det(1 - \frac{\Delta t}{2} J_k)$. -/
theorem det_stratonovichGrassmannMatrix {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (J : Fin N → Matrix ι ι ℝ) :
    (stratonovichGrassmannMatrix dt J).det =
      ∏ k : Fin N, ((1 : Matrix ι ι ℝ) - (dt / 2) • J k).det := by
  rw [(stratonovichGrassmannMatrix_blockTriangular dt J).det_fintype]
  refine Finset.prod_bij (fun (k : (Fin N)ᵒᵈ) _ ↦ OrderDual.ofDual k)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ OrderDual.ofDual_inj.mp h)
    (fun k _ ↦ ⟨OrderDual.toDual k, Finset.mem_univ _, rfl⟩) (fun k _ ↦ ?_)
  set k₀ : Fin N := OrderDual.ofDual k
  let e : ι ≃ {p : Fin N × ι // OrderDual.toDual p.1 = k} :=
    { toFun := fun i ↦ ⟨(k₀, i), rfl⟩, invFun := fun p ↦ p.1.2, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨t, i⟩, ht⟩ ↦ by have htk := OrderDual.ofDual_inj.mp ht; subst htk; rfl }
  rw [← Matrix.det_reindex_self e.symm]; congr 1; ext i j
  simp [e, Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.one_apply, k₀]

/-- Counterexample on $N = 2, \iota = \mathrm{Fin}\,1, \Delta t = 1, J_k = 1$ refuting the literal
display formula $\sum_t \det(\delta_{ij} - \Delta t\,\partial_j f_i[h])$ in Footnote 4 (where
$\det M = (1 - 1/2)^2 = 1/4$ whereas $\sum_{k : \mathrm{Fin}\,2} \det(1 - 1 \cdot 1) = 0$). -/
theorem footnote4_literal_formula_counterexample :
    (stratonovichGrassmannMatrix (1 : ℝ) (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).det ≠
      ∑ _k : Fin 2, ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
  rw [det_stratonovichGrassmannMatrix]; norm_num [Fin.prod_univ_two, Fin.sum_univ_two]

end JacobianDeterminant

/-! ### 5. Supersymmetry variations and invariance theorems -/

section SupersymmetryInvariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section RingVariations
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- General first-order Grassmann variation of `susyLagrangian` along field shifts
`(dh, dhDot, dhHat, dψ, dψDot, dpsiBar)`. -/
noncomputable def susyLagrangianVariation (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j)))
/-- Function-level unfolding of `susyLagrangianVariation`. -/
theorem susyLagrangianVariation_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    susyLagrangianVariation (A := A) H g T = fun h hDot hHat ψ ψDot psiBar dh dhDot dhHat dψ dψDot
      dpsiBar t ↦ ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j))) := (rfl)
@[simp, grind =] theorem susyLagrangianVariation_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) :
    susyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar t =
      ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j))) := (rfl)

/-- BRST variation (Eq. 8: $\delta h_i = \varepsilon \Psi_i, \delta \hat{h}_i = 0,
\delta \bar{\Psi}_i = \varepsilon \hat{h}_i, \delta \Psi_i = 0$) of `susyLagrangian`. -/
noncomputable def brstVariationSusyLagrangian (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  susyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
    (fun s i ↦ eps * ψDot s i) 0 0 0 (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t
/-- Function-level unfolding of `brstVariationSusyLagrangian`. -/
theorem brstVariationSusyLagrangian_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    brstVariationSusyLagrangian (A := A) H g T = fun h hDot hHat ψ ψDot psiBar eps t ↦
      susyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
        (fun s i ↦ eps * ψDot s i) 0 0 0 (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t := (rfl)
@[simp, grind =] theorem brstVariationSusyLagrangian_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) :
    brstVariationSusyLagrangian H g T h hDot hHat ψ ψDot psiBar eps t =
      susyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
        (fun s i ↦ eps * ψDot s i) 0 0 0 (fun s i ↦ eps * algebraMap ℝ A (hHat s i)) t := (rfl)

/-- Pointwise BRST supersymmetry invariance of the standard MSRJD Lagrangian
$\delta_{\mathrm{BRST}} \mathcal{L}_{\mathrm{SUSY}}(t) = 0$ (Eq. 8). -/
theorem brstVariationSusyLagrangian_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1)
    (hSchwarz : ∀ i j k : ι,
      coordPartial k (coordPartial j (fun y ↦ langevinDrift H g y i)) (h t) =
      coordPartial j (coordPartial k (fun y ↦ langevinDrift H g y i)) (h t)) :
    brstVariationSusyLagrangian H g T h hDot hHat ψ ψDot psiBar eps t = 0 := by
  rw [brstVariationSusyLagrangian_apply, susyLagrangianVariation_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2nd : (∑ j : ι, ∑ k : ι, (eps * ψ t k) * algebraMap ℝ A (coordPartial k (coordPartial j
      (fun y ↦ langevinDrift H g y i)) (h t)) * ψ t j) = 0 :=
    sum_odd_hessian_second_var_eq_zero _ (fun j k ↦ hSchwarz i j k) eps (ψ t) hψ
  simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, sub_zero, add_zero, Finset.sum_mul,
    h2nd, forwardFrechetOp_apply, Algebra.smul_def, mul_sub]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [Algebra.commutes (hHat t i) eps, mul_assoc (eps * algebraMap ℝ A (hHat t i)),
        ← Algebra.commutes _ (ψ t x), ← mul_assoc], Algebra.commutes (hHat t i) eps]
  exact sub_self _

/-- General first-order Grassmann variation of `onsagerMachlupLagrangian`. -/
noncomputable def onsagerMachlupLagrangianVariation (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (algebraMap ℝ A (forwardNoise H g h hDot t i / (2 * T)) * (dhDot t i -
  ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j)))
/-- Function-level unfolding of `onsagerMachlupLagrangianVariation`. -/
theorem onsagerMachlupLagrangianVariation_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    onsagerMachlupLagrangianVariation (A := A) H g T = fun h hDot ψ ψDot psiBar dh dhDot dψ dψDot
      dpsiBar t ↦ ∑ i : ι, (algebraMap ℝ A (forwardNoise H g h hDot t i / (2 * T)) * (dhDot t i -
  ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j))) := (rfl)
@[simp, grind =] theorem onsagerMachlupLagrangianVariation_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) :
    onsagerMachlupLagrangianVariation H g T h hDot ψ ψDot psiBar dh dhDot dψ dψDot dpsiBar t =
      ∑ i : ι, (algebraMap ℝ A (forwardNoise H g h hDot t i / (2 * T)) * (dhDot t i -
  ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) -
  dpsiBar t i * forwardFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i - ∑ j : ι,
    ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (coordPartial j
        (fun y ↦ langevinDrift H g y i)) (h t))) * ψ t j +
      algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t)) * dψ t j))) := (rfl)

/-- BRST variation ($\delta h_i = \varepsilon\Psi_i, \delta\bar{\Psi}_i =
\frac{\varepsilon}{2T}\eta_i[h], \delta\Psi_i = 0$) of `onsagerMachlupLagrangian`. -/
noncomputable def brstVariationOnsagerMachlup (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  onsagerMachlupLagrangianVariation H g T h hDot ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
    (fun s i ↦ eps * ψDot s i) 0 0
    (fun s i ↦ eps * algebraMap ℝ A (forwardNoise H g h hDot s i / (2 * T))) t
/-- Function-level unfolding of `brstVariationOnsagerMachlup`. -/
theorem brstVariationOnsagerMachlup_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    brstVariationOnsagerMachlup (A := A) H g T = fun h hDot ψ ψDot psiBar eps t ↦
      onsagerMachlupLagrangianVariation H g T h hDot ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
        (fun s i ↦ eps * ψDot s i) 0 0
        (fun s i ↦ eps * algebraMap ℝ A (forwardNoise H g h hDot s i / (2 * T))) t := (rfl)
@[simp, grind =] theorem brstVariationOnsagerMachlup_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) :
    brstVariationOnsagerMachlup H g T h hDot ψ ψDot psiBar eps t =
      onsagerMachlupLagrangianVariation H g T h hDot ψ ψDot psiBar (fun s i ↦ eps * ψ s i)
        (fun s i ↦ eps * ψDot s i) 0 0
        (fun s i ↦ eps * algebraMap ℝ A (forwardNoise H g h hDot s i / (2 * T))) t := (rfl)

/-- Pointwise BRST supersymmetry invariance of the Onsager–Machlup Lagrangian
$\delta_{\mathrm{BRST}} \mathcal{L}_{\mathrm{OM}}(t) = 0$. -/
theorem brstVariationOnsagerMachlup_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ ψDot psiBar : ℝ → ι → A) (eps : A) (t : ℝ) (hψ : ∀ i : ι, ψ t i ∈ 𝒜 1)
    (hSchwarz : ∀ i j k : ι,
      coordPartial k (coordPartial j (fun y ↦ langevinDrift H g y i)) (h t) =
      coordPartial j (coordPartial k (fun y ↦ langevinDrift H g y i)) (h t)) :
    brstVariationOnsagerMachlup H g T h hDot ψ ψDot psiBar eps t = 0 := by
  rw [brstVariationOnsagerMachlup_apply, onsagerMachlupLagrangianVariation_apply]
  have hbrst := brstVariationSusyLagrangian_eq_zero H g T h hDot
    (fun s i ↦ forwardNoise H g h hDot s i / (2 * T)) ψ ψDot psiBar eps t hψ hSchwarz
  rw [brstVariationSusyLagrangian_apply, susyLagrangianVariation_apply] at hbrst
  simpa only [Pi.zero_apply, zero_mul, mul_zero, zero_add, sub_zero, add_zero] using hbrst

/-- General first-order Grassmann variation of `factorizedAdjointSusyLagrangian`. -/
noncomputable def factorizedAdjointSusyLagrangianVariation (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) + algebraMap ℝ A (hHat t i) *
    (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
      (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i -
  algebraMap ℝ A (1 / T) * ((dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ g y i) (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A
    (hDot t i - g (h t) i) * ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H)
    (h t))) + dψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i +
  ∑ j : ι, ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial j
      (coordPartial i H) y + coordPartial j (fun z ↦ g z i) y) (h t))) * psiBar t j +
    algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) +
      coordPartial j (fun y ↦ g y i) (h t)) * dpsiBar t j)))
/-- Function-level unfolding of `factorizedAdjointSusyLagrangianVariation`. -/
theorem factorizedAdjointSusyLagrangianVariation_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) : factorizedAdjointSusyLagrangianVariation (A := A) H g T = fun h hDot hHat ψ psiBar
      psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot t ↦ ∑ i : ι, (dhHat t i * algebraMap ℝ A
  (forwardNoise H g h hDot t i) + algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j *
    algebraMap ℝ A (coordPartial j (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A
  (2 * T * hHat t i) * dhHat t i - algebraMap ℝ A (1 / T) * ((dhDot t i - ∑ j : ι, dh t j *
    algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t))) * algebraMap ℝ A (coordPartial i H
    (h t)) + algebraMap ℝ A (hDot t i - g (h t) i) * ∑ j : ι, dh t j * algebraMap ℝ A
    (coordPartial j (coordPartial i H) (h t))) + dψ t i * revAdjointFrechetOp H g h psiBar
  psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j : ι, ((∑ k : ι, dh t k * algebraMap ℝ A
    (coordPartial k (fun y ↦ coordPartial j (coordPartial i H) y +
      coordPartial j (fun z ↦ g z i) y) (h t))) * psiBar t j + algebraMap ℝ A
    (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t)) *
      dpsiBar t j))) := (rfl)
@[simp, grind =] theorem factorizedAdjointSusyLagrangianVariation_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dhHat dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot dh dhDot dhHat
        dψ dpsiBar dpsiBarDot t =
      ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i -
  algebraMap ℝ A (1 / T) * ((dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ g y i) (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A
    (hDot t i - g (h t) i) * ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H)
    (h t))) + dψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i +
  ∑ j : ι, ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial j
      (coordPartial i H) y + coordPartial j (fun z ↦ g z i) y) (h t))) * psiBar t j +
    algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) +
      coordPartial j (fun y ↦ g y i) (h t)) * dpsiBar t j))) := (rfl)

/-- First extended Parisi–Sourlas variation $\mathrm{PS}_1$ (Eq. 12:
$\delta h_i = \varepsilon T \bar{\Psi}_i$,
$\delta \hat{h}_i = \varepsilon(\dot{\bar{\Psi}}_i - \sum_j \partial_j g_i[h]\bar{\Psi}_j)$,
$\delta \Psi_i = \varepsilon(\dot{h}_i - g_i[h] - T\hat{h}_i)$, $\delta\bar{\Psi}_i = 0$) of
`factorizedAdjointSusyLagrangian`. -/
noncomputable def ps1VariationFactorizedAdjointSusy (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
    (fun s i ↦ eps * (psiBarDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
    (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) 0 0 t
/-- Function-level unfolding of `ps1VariationFactorizedAdjointSusy`. -/
theorem ps1VariationFactorizedAdjointSusy_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    ps1VariationFactorizedAdjointSusy (A := A) H g T = fun h hDot hHat ψ psiBar psiBarDot eps t ↦
      factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) (fun s i ↦ eps * (psiBarDot s i -
          ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
        (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) 0 0 t := (rfl)
@[simp, grind =] theorem ps1VariationFactorizedAdjointSusy_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) :
    ps1VariationFactorizedAdjointSusy H g T h hDot hHat ψ psiBar psiBarDot eps t =
      factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) (fun s i ↦ eps * (psiBarDot s i -
          ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
        (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) 0 0 t := (rfl)

private lemma factorized_ps_eq_zero_core {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) (dhHat dψ : ℝ → ι → A)
    (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial j (coordPartial i H) y +
      coordPartial j (fun z ↦ g z i) y) (h t) = coordPartial j (fun y ↦
      coordPartial k (coordPartial i H) y + coordPartial k (fun z ↦ g z i) y) (h t))
    (hmode : ∀ i : ι, (dhHat t i = eps * (psiBarDot t i -
        ∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t)) * psiBar t j) ∧
        dψ t i = eps * algebraMap ℝ A (hDot t i - g (h t) i - T * hHat t i)) ∨
      (dhHat t i = eps * ∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)) *
        psiBar t j ∧ dψ t i = eps * algebraMap ℝ A (-(coordPartial i H (h t) - T * hHat t i)))) :
    factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
      (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
      (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i) dhHat dψ 0 0 t = 0 := by
  rw [factorizedAdjointSusyLagrangianVariation_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hterm2 := ps_hHat_dNoise_identity T (hHat t i)
    (fun j ↦ coordPartial j (coordPartial i H) (h t))
    (fun j ↦ coordPartial j (fun y ↦ g y i) (h t)) eps (psiBarDot t i) (psiBar t)
  have hterm3 := ps_driving_potential_identity hT (coordPartial i H (h t)) (hDot t i - g (h t) i)
    (fun j ↦ coordPartial j (coordPartial i H) (h t))
    (fun j ↦ coordPartial j (fun y ↦ g y i) (h t)) eps (psiBarDot t i) (psiBar t)
  have h2nd := factorized_ps_second_var_zero _ (fun j k ↦ hSchwarz i j k)
    (fun j ↦ coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t))
    T eps (ψ t i) (psiBar t) hpsiBar
  simp_rw [coordPartial_langevinDrift H g (h t) i _ (hH1 i _) (hg1 i _), Pi.zero_apply]
  rw [h2nd, add_zero]
  rcases hmode i with ⟨hh, hd⟩ | ⟨hh, hd⟩ <;>
    · rw [show ∀ a b c d e : A, a + b - c - d + e = (a - c) + b - d + e by intros; abel,
        hh, hd, revAdjointFrechetOp_eq_neg_add_sums, ps1_hat_term, hterm2, hterm3]
      simp only [forwardNoise_apply, langevinDrift_apply, map_add, map_sub, map_neg, map_mul,
        map_ofNat]; noncomm_ring

/-- Pointwise $\mathrm{PS}_1$ supersymmetry invariance of $\mathbb{L}_{\mathrm{SUSY}}^\dagger$
with zero boundary terms: $\delta_{\mathrm{PS}_1} \mathbb{L}_{\mathrm{SUSY}}^\dagger(t) = 0$
(Eqs. 12 & 21). -/
theorem ps1VariationFactorizedAdjointSusy_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ)
    (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial j (coordPartial i H) y +
      coordPartial j (fun z ↦ g z i) y) (h t) = coordPartial j (fun y ↦
      coordPartial k (coordPartial i H) y + coordPartial k (fun z ↦ g z i) y) (h t)) :
    ps1VariationFactorizedAdjointSusy H g T h hDot hHat ψ psiBar psiBarDot eps t = 0 := by
  rw [ps1VariationFactorizedAdjointSusy_apply]
  exact factorized_ps_eq_zero_core hT h hDot hHat ψ psiBar psiBarDot eps t _ _
    hpsiBar hH1 hg1 hSchwarz fun i ↦ Or.inl ⟨by simp [Algebra.smul_def], rfl⟩

/-- Dual extended Parisi–Sourlas variation $\mathrm{PS}_2$ (Eq. 13:
$\delta h_i = \varepsilon T \bar{\Psi}_i$,
$\delta \hat{h}_i = \varepsilon \sum_j \partial_i\partial_j\mathcal{H}[h]\bar{\Psi}_j$,
$\delta \Psi_i = -\varepsilon(\partial_i\mathcal{H}[h] - T\hat{h}_i)$, $\delta\bar{\Psi}_i = 0$)
of `factorizedAdjointSusyLagrangian`. -/
noncomputable def ps2VariationFactorizedAdjointSusy (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
    (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
    (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i)) 0 0 t
/-- Function-level unfolding of `ps2VariationFactorizedAdjointSusy`. -/
theorem ps2VariationFactorizedAdjointSusy_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    ps2VariationFactorizedAdjointSusy (A := A) H g T = fun h hDot hHat ψ psiBar psiBarDot eps t ↦
      factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
        (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i)) 0 0 t := (rfl)
@[simp, grind =] theorem ps2VariationFactorizedAdjointSusy_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) :
    ps2VariationFactorizedAdjointSusy H g T h hDot hHat ψ psiBar psiBarDot eps t =
      factorizedAdjointSusyLagrangianVariation H g T h hDot hHat ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ eps * ∑ j : ι, coordPartial i (coordPartial j H) (h s) • psiBar s j)
        (fun s i ↦ -eps * algebraMap ℝ A (coordPartial i H (h s) - T * hHat s i)) 0 0 t := (rfl)

/-- Pointwise $\mathrm{PS}_2$ supersymmetry invariance of $\mathbb{L}_{\mathrm{SUSY}}^\dagger$
with zero boundary terms: $\delta_{\mathrm{PS}_2} \mathbb{L}_{\mathrm{SUSY}}^\dagger(t) = 0$
(Eqs. 13 & 21). -/
theorem ps2VariationFactorizedAdjointSusy_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    (h hDot hHat : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ)
    (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial j (coordPartial i H) y +
      coordPartial j (fun z ↦ g z i) y) (h t) = coordPartial j (fun y ↦
      coordPartial k (coordPartial i H) y + coordPartial k (fun z ↦ g z i) y) (h t)) :
    ps2VariationFactorizedAdjointSusy H g T h hDot hHat ψ psiBar psiBarDot eps t = 0 := by
  rw [ps2VariationFactorizedAdjointSusy_apply]
  exact factorized_ps_eq_zero_core hT h hDot hHat ψ psiBar psiBarDot eps t _ _ hpsiBar hH1 hg1
    hSchwarz fun i ↦ Or.inr ⟨by simp [hHessSymm i, Algebra.smul_def],
      by rw [neg_mul, map_neg, mul_neg]⟩

/-- General first-order Grassmann variation of `adjointSusyLagrangian`. -/
noncomputable def adjointSusyLagrangianVariation (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hHat : ℝ → ι → ℝ) (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A)
    (t : ℝ) : A := ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i +
  algebraMap ℝ A (1 / T) * ((∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y i)
    (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A (g (h t) i) * ∑ j : ι,
    dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) - dpsiBar t i *
  adjointTransposeFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i + ∑ j : ι, ((∑ k : ι,
    dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j + algebraMap ℝ A (coordPartial i
      (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) * dψ t j)))
/-- Function-level unfolding of `adjointSusyLagrangianVariation`. -/
theorem adjointSusyLagrangianVariation_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    adjointSusyLagrangianVariation (A := A) H g T = fun h hDot hHat ψ ψDot psiBar dh dhDot dhHat
      dψ dψDot dpsiBar t ↦ ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i +
  algebraMap ℝ A (1 / T) * ((∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y i)
    (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A (g (h t) i) * ∑ j : ι,
    dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) - dpsiBar t i *
  adjointTransposeFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i + ∑ j : ι, ((∑ k : ι,
    dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j + algebraMap ℝ A (coordPartial i
      (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) * dψ t j))) := (rfl)
@[simp, grind =] theorem adjointSusyLagrangianVariation_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot hHat : ℝ → ι → ℝ)
    (ψ ψDot psiBar dh dhDot dhHat dψ dψDot dpsiBar : ℝ → ι → A) (t : ℝ) :
    adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar dh dhDot dhHat dψ dψDot
      dpsiBar t = ∑ i : ι, (dhHat t i * algebraMap ℝ A (forwardNoise H g h hDot t i) +
  algebraMap ℝ A (hHat t i) * (dhDot t i - ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
    (fun y ↦ langevinDrift H g y i) (h t))) - algebraMap ℝ A (2 * T * hHat t i) * dhHat t i +
  algebraMap ℝ A (1 / T) * ((∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j (fun y ↦ g y i)
    (h t))) * algebraMap ℝ A (coordPartial i H (h t)) + algebraMap ℝ A (g (h t) i) * ∑ j : ι,
    dh t j * algebraMap ℝ A (coordPartial j (coordPartial i H) (h t))) - dpsiBar t i *
  adjointTransposeFrechetOp H g h ψ ψDot t i - psiBar t i * (dψDot t i + ∑ j : ι, ((∑ k : ι,
    dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t))) * ψ t j + algebraMap ℝ A (coordPartial i
      (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) * dψ t j))) := (rfl)

/-- First extended Parisi–Sourlas variation $\mathrm{PS}_1$ (Eq. 12) of `adjointSusyLagrangian`,
with $\delta\dot{\Psi}_i =
\varepsilon(\ddot{h}_i - \sum_j \partial_j g_i[h]\dot{h}_j - T\dot{\hat{h}}_i)$. -/
noncomputable def ps1VariationAdjointSusy (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ)
    (h hDot hDDot hHat hHatDot : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A) (eps : A)
    (t : ℝ) : A := adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
  (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
  (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
  (fun s i ↦ eps * (psiBarDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
  (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) (fun s i ↦ eps *
    algebraMap ℝ A (hDDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) * hDot s j -
      T * hHatDot s i)) 0 t
/-- Function-level unfolding of `ps1VariationAdjointSusy`. -/
theorem ps1VariationAdjointSusy_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    ps1VariationAdjointSusy (A := A) H g T = fun h hDot hDDot hHat hHatDot ψ ψDot psiBar psiBarDot
      eps t ↦ adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
  (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
  (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
  (fun s i ↦ eps * (psiBarDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
  (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) (fun s i ↦ eps *
    algebraMap ℝ A (hDDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) * hDot s j -
      T * hHatDot s i)) 0 t := (rfl)
@[simp, grind =] theorem ps1VariationAdjointSusy_apply (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot hDDot hHat hHatDot : ℝ → ι → ℝ) (ψ ψDot psiBar psiBarDot : ℝ → ι → A)
    (eps : A) (t : ℝ) :
    ps1VariationAdjointSusy H g T h hDot hDDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t =
      adjointSusyLagrangianVariation H g T h hDot hHat ψ ψDot psiBar
  (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
  (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
  (fun s i ↦ eps * (psiBarDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) • psiBar s j))
  (fun s i ↦ eps * algebraMap ℝ A (hDot s i - g (h s) i - T * hHat s i)) (fun s i ↦ eps *
    algebraMap ℝ A (hDDot s i - ∑ j : ι, coordPartial j (fun y ↦ g y i) (h s) * hDot s j -
      T * hHatDot s i)) 0 t := (rfl)

end RingVariations

section NormedVariations
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Pointwise total-derivative identity for the $\mathrm{PS}_1$ variation of
$\mathcal{L}_{\mathrm{SUSY}}^\dagger$ (Eqs. 9 & 12):
$\delta_{\mathrm{PS}_1} \mathcal{L}_{\mathrm{SUSY}}^\dagger(t) =
\varepsilon \frac{d}{dt} \sum_i \bar{\Psi}_i(t)(\eta_i[h](t) - T\hat{h}_i(t))$. -/
theorem ps1VariationAdjointSusy_eq_deriv {𝒜 : ZMod 2 → Submodule ℝ A} [IsSuperCommutative 𝒜]
    {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    {h hDot hDDot hHat hHatDot : ℝ → ι → ℝ} {ψ ψDot psiBar psiBarDot : ℝ → ι → A} (eps : A)
    {t : ℝ} (heps : eps ∈ 𝒜 1) (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u))
      (h t j))
    (hg1 : ∀ i j : ι, DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial i (coordPartial j H) y +
      coordPartial i (fun z ↦ g z j) y) (h t) = coordPartial i (fun y ↦
      coordPartial k (coordPartial j H) y + coordPartial k (fun z ↦ g z j) y) (h t))
    (hhDot : ∀ i : ι, HasDerivAt (fun s ↦ hDot s i) (hDDot t i) t)
    (hhHat : ∀ i : ι, HasDerivAt (fun s ↦ hHat s i) (hHatDot t i) t)
    (hdH_chain : ∀ i : ι, HasDerivAt (fun s ↦ coordPartial i H (h s))
      (∑ j : ι, coordPartial j (coordPartial i H) (h t) * hDot t j) t)
    (hg_chain : ∀ i : ι, HasDerivAt (fun s ↦ g (h s) i)
      (∑ j : ι, coordPartial j (fun y ↦ g y i) (h t) * hDot t j) t)
    (hpsiBar_deriv : ∀ i : ι, HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t) :
    HasDerivAt (fun s ↦ eps * ∑ i : ι,
        psiBar s i * algebraMap ℝ A (forwardNoise H g h hDot s i - T * hHat s i))
      (ps1VariationAdjointSusy H g T h hDot hDDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t)
      t := by
  have hsum_deriv : HasDerivAt (fun s ↦ eps * ∑ i : ι,
        psiBar s i * algebraMap ℝ A (forwardNoise H g h hDot s i - T * hHat s i))
      (eps * ∑ i : ι, (psiBarDot t i *
          algebraMap ℝ A (forwardNoise H g h hDot t i - T * hHat t i) +
        psiBar t i * algebraMap ℝ A (hDDot t i +
          ∑ j : ι, coordPartial j (coordPartial i H) (h t) * hDot t j -
          ∑ j : ι, coordPartial j (fun y ↦ g y i) (h t) * hDot t j - T * hHatDot t i))) t := by
    refine HasDerivAt.const_mul eps (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hsc := ((((hhDot i).add (hdH_chain i)).sub (hg_chain i)).sub
      ((hhHat i).const_mul T)).congr_of_eventuallyEq
      (show (fun s ↦ forwardNoise H g h hDot s i - T * hHat s i) =ᶠ[nhds t] _ from
        Filter.Eventually.of_forall fun s ↦ by
          simp only [forwardNoise_apply, langevinDrift_apply, Pi.add_apply, Pi.sub_apply]; ring)
    exact (hpsiBar_deriv i).fun_mul
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hsc.smul_const (1 : A))
  convert hsum_deriv using 1
  rw [ps1VariationAdjointSusy_apply, adjointSusyLagrangianVariation_apply]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  have h2nd_total : (∑ i : ι, ∑ j : ι, psiBar t i * ((∑ k : ι,
      (eps * algebraMap ℝ A T * psiBar t k) * algebraMap ℝ A (coordPartial k (fun y ↦
        coordPartial i (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t))) *
      ψ t j)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    trans ((-(eps * algebraMap ℝ A T) * ∑ i : ι, ∑ k : ι, algebraMap ℝ A (coordPartial k (fun y ↦
        coordPartial i (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t)) *
        (psiBar t i * psiBar t k)) * ψ t j)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc (psiBar t i), ← mul_assoc (psiBar t i), ← mul_assoc (psiBar t i),
        ← mul_assoc (psiBar t i), odd_mul_odd_comm (hpsiBar i) heps, neg_mul, neg_mul, neg_mul,
        neg_mul, mul_assoc eps (psiBar t i) (algebraMap ℝ A T), ← Algebra.commutes T (psiBar t i),
        ← mul_assoc eps (algebraMap ℝ A T) (psiBar t i),
        mul_assoc (eps * algebraMap ℝ A T * psiBar t i) (psiBar t k),
        mul_assoc (eps * algebraMap ℝ A T) (psiBar t i),
        Algebra.commutes _ (psiBar t i * psiBar t k), ← mul_assoc (eps * algebraMap ℝ A T)]
      simp only [neg_mul, mul_assoc]
    · rw [sum_symm_mul_odd_eq_zero _ (fun i k ↦ hSchwarz i j k) (psiBar t) hpsiBar,
        mul_zero, zero_mul]
  have hferm_swap : (∑ i : ι, psiBar t i * ∑ j : ι, algebraMap ℝ A (coordPartial i
      (coordPartial j H) (h t) + coordPartial i (fun y ↦ g y j) (h t)) * (eps * algebraMap ℝ A
      (hDot t j - g (h t) j - T * hHat t j))) = ∑ i : ι, ∑ j : ι, (algebraMap ℝ A
      (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t)) *
      psiBar t j) * (eps * algebraMap ℝ A (hDot t i - g (h t) i - T * hHat t i)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hHessSymm j i, ← mul_assoc, Algebra.commutes]
  have hXH_swap : (∑ i : ι, eps * (algebraMap ℝ A (hDot t i) * ∑ j : ι, algebraMap ℝ A
      (coordPartial j (coordPartial i H) (h t)) * psiBar t j)) = ∑ i : ι, eps * (psiBar t i *
      algebraMap ℝ A (∑ j : ι, coordPartial j (coordPartial i H) (h t) * hDot t j)) := by
    simp_rw [← Finset.mul_sum]; congr 1
    simp_rw [map_sum, map_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hHessSymm j i, ← mul_assoc, mul_assoc (algebraMap ℝ A (hDot t j)),
      Algebra.commutes (coordPartial i (coordPartial j H) (h t)) (psiBar t i), ← mul_assoc,
      Algebra.commutes (hDot t j) (psiBar t i), mul_assoc (psiBar t i),
      ← map_mul (algebraMap ℝ A), mul_comm (hDot t j), map_mul]
  refine (sum_adjoint_ps1_rearrange (psiBar t) (ψ t) _ _ _ h2nd_total hferm_swap).trans ?_
  trans (∑ i : ι, (eps * (psiBarDot t i * algebraMap ℝ A (forwardNoise H g h hDot t i -
      T * hHat t i) + psiBar t i * algebraMap ℝ A (hDDot t i - ∑ j : ι, coordPartial j
      (fun y ↦ g y i) (h t) * hDot t j - T * hHatDot t i)) + eps * (algebraMap ℝ A (hDot t i) *
      ∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)) * psiBar t j)))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [coordPartial_langevinDrift H g (h t) i _ (hH1 i _) (hg1 i _)]
    simp only [forwardNoise_apply, langevinDrift_apply, Algebra.smul_def]
    exact ps1_adjoint_per_coord hT _ _ eps _ (psiBar t i) (psiBar t) heps (hpsiBar i) hpsiBar
  · rw [Finset.sum_add_distrib, hXH_swap, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, add_assoc, ← mul_add (psiBar t i), ← map_add]; congr 3; abel_nf

/-- Boundary-term theorem for the $\mathrm{PS}_1$ variation of $S_{\mathrm{SUSY}}^\dagger$ over
$[0, t_f]$ (Eqs. 9 & 12). -/
theorem ps1VariationAdjointSusyAction_eq_sub [CompleteSpace A] {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] {H : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {T : ℝ} (hT : T ≠ 0)
    (tf : ℝ) {h hDot hDDot hHat hHatDot : ℝ → ι → ℝ} {ψ ψDot psiBar psiBarDot : ℝ → ι → A}
    (eps : A) (heps : eps ∈ 𝒜 1)
    (hpsiBar : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hH1 : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      DifferentiableAt ℝ (fun u ↦ coordPartial i H (Function.update (h t) j u)) (h t j))
    (hg1 : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      DifferentiableAt ℝ (fun u ↦ g (Function.update (h t) j u) i) (h t j))
    (hHessSymm : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j : ι,
      coordPartial i (coordPartial j H) (h t) = coordPartial j (coordPartial i H) (h t))
    (hSchwarz : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial i
      (coordPartial j H) y + coordPartial i (fun z ↦ g z j) y) (h t) = coordPartial i (fun y ↦
      coordPartial k (coordPartial j H) y + coordPartial k (fun z ↦ g z j) y) (h t))
    (hhDot : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ hDot s i) (hDDot t i) t)
    (hhHat : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ hHat s i) (hHatDot t i) t)
    (hdH_chain : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ coordPartial i H (h s))
      (∑ j : ι, coordPartial j (coordPartial i H) (h t) * hDot t j) t)
    (hg_chain : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι, HasDerivAt (fun s ↦ g (h s) i)
      (∑ j : ι, coordPartial j (fun y ↦ g y i) (h t) * hDot t j) t)
    (hpsiBar_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) tf, ∀ i : ι,
      HasDerivAt (fun s ↦ psiBar s i) (psiBarDot t i) t)
    (hint : IntervalIntegrable (ps1VariationAdjointSusy H g T h hDot hDDot hHat hHatDot ψ ψDot
      psiBar psiBarDot eps) volume 0 tf) :
    ∫ t in (0 : ℝ)..tf,
        ps1VariationAdjointSusy H g T h hDot hDDot hHat hHatDot ψ ψDot psiBar psiBarDot eps t =
      eps * ∑ i : ι, psiBar tf i * algebraMap ℝ A (forwardNoise H g h hDot tf i - T * hHat tf i) -
      eps * ∑ i : ι, psiBar 0 i * algebraMap ℝ A (forwardNoise H g h hDot 0 i - T * hHat 0 i) :=
  integral_eq_sub_of_hasDerivAt (fun t ht ↦ ps1VariationAdjointSusy_eq_deriv hT eps heps
    (hpsiBar t ht) (hH1 t ht) (hg1 t ht) (hHessSymm t ht) (hSchwarz t ht) (hhDot t ht)
    (hhHat t ht) (hdH_chain t ht) (hg_chain t ht) (hpsiBar_deriv t ht)) hint

end NormedVariations

section OMVariations
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- General first-order Grassmann variation of `factorizedAdjointOnsagerMachlupLagrangian`. -/
noncomputable def factorizedAdjointOnsagerMachlupLagrangianVariation (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) : A := ∑ i : ι,
  (algebraMap ℝ A (revAdjointNoise H g h hDot t i / (2 * T)) * (-dhDot t i + ∑ j : ι, dh t j *
    algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i)
      (h t))) + dψ t i * revAdjointFrechetOp H g h psiBar psiBarDot t i + ψ t i *
    (-dpsiBarDot t i + ∑ j : ι, ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦
        coordPartial j (coordPartial i H) y + coordPartial j (fun z ↦ g z i) y) (h t))) *
      psiBar t j + algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) +
        coordPartial j (fun y ↦ g y i) (h t)) * dpsiBar t j)))
/-- Function-level unfolding of `factorizedAdjointOnsagerMachlupLagrangianVariation`. -/
theorem factorizedAdjointOnsagerMachlupLagrangianVariation_def (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    factorizedAdjointOnsagerMachlupLagrangianVariation (A := A) H g T = fun h hDot ψ psiBar
      psiBarDot dh dhDot dψ dpsiBar dpsiBarDot t ↦ ∑ i : ι, (algebraMap ℝ A (revAdjointNoise H g h
        hDot t i / (2 * T)) * (-dhDot t i + ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
          (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t))) + dψ t i *
        revAdjointFrechetOp H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j : ι,
          ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial j
              (coordPartial i H) y + coordPartial j (fun z ↦ g z i) y) (h t))) * psiBar t j +
            algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) +
              coordPartial j (fun y ↦ g y i) (h t)) * dpsiBar t j))) := (rfl)
@[simp, grind =] theorem factorizedAdjointOnsagerMachlupLagrangianVariation_apply
    (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ)
    (ψ psiBar psiBarDot dh dhDot dψ dpsiBar dpsiBarDot : ℝ → ι → A) (t : ℝ) :
    factorizedAdjointOnsagerMachlupLagrangianVariation H g T h hDot ψ psiBar psiBarDot
        dh dhDot dψ dpsiBar dpsiBarDot t = ∑ i : ι, (algebraMap ℝ A (revAdjointNoise H g h
          hDot t i / (2 * T)) * (-dhDot t i + ∑ j : ι, dh t j * algebraMap ℝ A (coordPartial j
            (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t))) + dψ t i *
          revAdjointFrechetOp H g h psiBar psiBarDot t i + ψ t i * (-dpsiBarDot t i + ∑ j : ι,
            ((∑ k : ι, dh t k * algebraMap ℝ A (coordPartial k (fun y ↦ coordPartial j
                (coordPartial i H) y + coordPartial j (fun z ↦ g z i) y) (h t))) * psiBar t j +
              algebraMap ℝ A (coordPartial j (coordPartial i H) (h t) +
                coordPartial j (fun y ↦ g y i) (h t)) * dpsiBar t j))) := (rfl)

/-- Parisi–Sourlas Onsager–Machlup variation $\mathrm{PS}_{\mathrm{OM}}$
($\delta h_i = \varepsilon T\bar{\Psi}_i, \delta\Psi_i = -\frac{\varepsilon}{2}\bar{\eta}_i[h],
\delta\bar{\Psi}_i = 0$) of `factorizedAdjointOnsagerMachlupLagrangian`. -/
noncomputable def psOMVariationFactorizedAdjointOM (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ) : A :=
  factorizedAdjointOnsagerMachlupLagrangianVariation H g T h hDot ψ psiBar psiBarDot
    (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
    (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
    (fun s i ↦ -eps * algebraMap ℝ A (revAdjointNoise H g h hDot s i / 2)) 0 0 t
/-- Function-level unfolding of `psOMVariationFactorizedAdjointOM`. -/
theorem psOMVariationFactorizedAdjointOM_def (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (T : ℝ) :
    psOMVariationFactorizedAdjointOM (A := A) H g T = fun h hDot ψ psiBar psiBarDot eps t ↦
      factorizedAdjointOnsagerMachlupLagrangianVariation H g T h hDot ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ -eps * algebraMap ℝ A (revAdjointNoise H g h hDot s i / 2)) 0 0 t := (rfl)
@[simp, grind =] theorem psOMVariationFactorizedAdjointOM_apply (H : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (T : ℝ) (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A)
    (eps : A) (t : ℝ) :
    psOMVariationFactorizedAdjointOM H g T h hDot ψ psiBar psiBarDot eps t =
      factorizedAdjointOnsagerMachlupLagrangianVariation H g T h hDot ψ psiBar psiBarDot
        (fun s i ↦ eps * algebraMap ℝ A T * psiBar s i)
        (fun s i ↦ eps * algebraMap ℝ A T * psiBarDot s i)
        (fun s i ↦ -eps * algebraMap ℝ A (revAdjointNoise H g h hDot s i / 2)) 0 0 t := (rfl)

/-- Pointwise $\mathrm{PS}_{\mathrm{OM}}$ supersymmetry invariance of
$\mathbb{L}_{\mathrm{OM}}^\dagger$:
$\delta_{\mathrm{PS}_{\mathrm{OM}}} \mathbb{L}_{\mathrm{OM}}^\dagger(t) = 0$. -/
theorem psOMVariationFactorizedAdjointOM_eq_zero {𝒜 : ZMod 2 → Submodule ℝ A}
    [IsSuperCommutative 𝒜] (H : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {T : ℝ} (hT : T ≠ 0)
    (h hDot : ℝ → ι → ℝ) (ψ psiBar psiBarDot : ℝ → ι → A) (eps : A) (t : ℝ)
    (hpsiBar : ∀ i : ι, psiBar t i ∈ 𝒜 1)
    (hSchwarz : ∀ i j k : ι, coordPartial k (fun y ↦ coordPartial j (coordPartial i H) y +
      coordPartial j (fun z ↦ g z i) y) (h t) = coordPartial j (fun y ↦
      coordPartial k (coordPartial i H) y + coordPartial k (fun z ↦ g z i) y) (h t)) :
    psOMVariationFactorizedAdjointOM H g T h hDot ψ psiBar psiBarDot eps t = 0 := by
  rw [psOMVariationFactorizedAdjointOM_apply,
    factorizedAdjointOnsagerMachlupLagrangianVariation_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hTdiv : algebraMap ℝ A (revAdjointNoise H g h hDot t i / (2 * T)) * algebraMap ℝ A T =
      algebraMap ℝ A (revAdjointNoise H g h hDot t i / 2) := by
    rw [← map_mul]; congr 1; field_simp [hT]
  let XH : A := ∑ j : ι, algebraMap ℝ A (coordPartial j (coordPartial i H) (h t)) * psiBar t j
  let Xg : A := ∑ j : ι, algebraMap ℝ A (coordPartial j (fun y ↦ g y i) (h t)) * psiBar t j
  have hsum : (∑ j : ι, (eps * algebraMap ℝ A T * psiBar t j) * algebraMap ℝ A
      (coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t))) =
      (eps * algebraMap ℝ A T) * (XH + Xg) := by
    rw [mul_add (eps * algebraMap ℝ A T)]; simp only [map_add, mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc (eps * algebraMap ℝ A T), Algebra.commutes]
  have h2nd := factorized_ps_second_var_zero _ (fun j k ↦ hSchwarz i j k)
    (fun j ↦ coordPartial j (coordPartial i H) (h t) + coordPartial j (fun y ↦ g y i) (h t))
    T eps (ψ t i) (psiBar t) hpsiBar
  simp only [Pi.zero_apply, mul_zero, add_zero, neg_zero, zero_add] at h2nd ⊢
  rw [hsum, revAdjointFrechetOp_eq_neg_add_sums, h2nd, add_zero, ← mul_neg, ← mul_add,
    ← mul_assoc _ (eps * _),
    ← mul_assoc (algebraMap ℝ A (revAdjointNoise H g h hDot t i / (2 * T))) eps,
    Algebra.commutes (revAdjointNoise H g h hDot t i / (2 * T)) eps, mul_assoc eps, hTdiv,
    neg_mul, mul_assoc, neg_mul, add_assoc (-psiBarDot t i) XH Xg, mul_assoc eps]
  exact add_neg_cancel _

end OMVariations

end SupersymmetryInvariance

/-! ### 6. Non-trivial exterior algebra witness -/

section ExteriorWitness

/-- Concrete nontrivial instantiation of the Grassmann superalgebra setup on
`ExteriorAlgebra ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))` equipped with `CliffordAlgebra.evenOdd 0`:
there exist odd elements `ε, ψ 0, ψ 1, psiBar 0, psiBar 1` with `ε * ψ 0 ≠ 0`. -/
theorem exteriorAlgebraGrassmannWitness :
    ∃ (ε : ExteriorAlgebra ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (ψ psiBar : Fin 2 → ExteriorAlgebra ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))),
      ε ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))) 1 ∧
      (∀ i : Fin 2, ψ i ∈ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))) 1) ∧
      (∀ i : Fin 2, psiBar i ∈ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ))) 1) ∧ ε * ψ 0 ≠ 0 := by
  let M := ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ); let Q : QuadraticForm ℝ M := 0
  let ε : ExteriorAlgebra ℝ M := ExteriorAlgebra.ι ℝ ((1 : ℝ), (0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ))
  let ψ : Fin 2 → ExteriorAlgebra ℝ M :=
    fun i ↦ ExteriorAlgebra.ι ℝ ((0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ))
  let psiBar : Fin 2 → ExteriorAlgebra ℝ M :=
    fun i ↦ ExteriorAlgebra.ι ℝ ((0 : ℝ), (0 : Fin 2 → ℝ), Pi.single i (1 : ℝ))
  refine ⟨ε, ψ, psiBar, CliffordAlgebra.ι_mem_evenOdd_one Q _,
    fun _ ↦ CliffordAlgebra.ι_mem_evenOdd_one Q _,
    fun _ ↦ CliffordAlgebra.ι_mem_evenOdd_one Q _, fun hzero ↦ ?_⟩
  let φε : Module.Dual ℝ M := LinearMap.fst ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  let φψ0 : Module.Dual ℝ M := (LinearMap.proj (0 : Fin 2)).comp
    ((LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp
      (LinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
  have h1 : CliffordAlgebra.contractLeft (Q := Q) φψ0
      (CliffordAlgebra.contractLeft (Q := Q) φε (ε * ψ 0)) = 0 := by
    rw [hzero, map_zero, map_zero]
  have h2 : CliffordAlgebra.contractLeft (Q := Q) φε (ε * ψ 0) = ψ 0 := by
    dsimp only [ε, ψ, φε, Q]
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
    change (1 : ℝ) • ψ 0 - _ * algebraMap ℝ _ (0 : ℝ) = ψ 0; simp
  have h3 : CliffordAlgebra.contractLeft (Q := Q) φψ0 (ψ 0) = 1 := by
    dsimp only [ψ, φψ0, Q]; rw [CliffordAlgebra.contractLeft_ι]; exact map_one _
  rw [h2, h3] at h1; exact one_ne_zero h1

end ExteriorWitness

end Papers.arxiv_2101_08766
