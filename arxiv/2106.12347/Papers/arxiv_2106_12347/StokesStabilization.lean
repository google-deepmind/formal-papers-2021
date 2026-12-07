module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Perturbed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hilbert-Space Nitsche–Ghost–Skeleton Stabilization and Equal-Order Spline Well-Posedness

Formalization of the discrete stabilized mixed Stokes system (Eqs. (45)–(46) in
`2Dstokes.tex`, `3Dstokes.tex`, and `immersogeometric_formulation.tex` of `arXiv:2106.12347`):

1. **Nitsche, ghost-penalty, and skeleton-penalty bilinear forms**:
   continuous Hilbert-space operators `stokesNitschePrimalForm`, `stokesGhostPenaltyForm`,
   `stokesSkeletonPenaltyForm`, and the stabilized mixed operator `stokesStabilizedMixedForm`
   (built on `ContinuousLinearMap.perturbedSaddleForm`).
2. **Coercivity above the sharp Nitsche penalty threshold (`4 * C_tr < β`)**:
   `isCoercive_stokesNitscheGhostForm` derives velocity coercivity from Burman–Hansbo's
   ghost-stabilized trace inverse inequality and discrete Korn/boundary control.
3. **Boffi–Brezzi–Fortin and coarse-kernel well-posedness**:
   `existsUnique_stokesStabilizedMixed`, `norm_stokesStabilizedMixed_bounds`, and the
   finite-dimensional coarse-kernel theorem `existsUnique_stokesStabilizedMixed_of_disjoint_ker`
   deriving inf–sup stability and coercivity on `b_h.ker` from `b_h.ker ⊓ s_skel.ker = ⊥`.
4. **Two-cell equal-order `k = 2` `C¹`-spline joint non-vacuity witness**:
   piecewise quadratic `C¹` splines `spline2Cell` on adjacent cells `(0, h) × (0, 1)` and
   `(h, 2 h) × (0, 1)` (`h = 1 / 32`, `μ = 1`, `β = 100`, `γ = 1 / 20`, `γ̃ = 1 / 2000`, `k = 2`)
   jointly instantiating `isCoercive_stokesNitscheGhostForm` (`C_tr = 5`, `4 * C_tr < β`),
   exhibiting an explicit spurious pressure mode `spline2CellSpuriousMode ∈ b_h.ker` that
   renders `γ = 0` singular (`spline2Cell_unstabilized_singular`), proving unique solvability for
   `γ = 1 / 20` (`spline2Cell_stabilized_existsUnique`), and demonstrating Nitsche indefiniteness
   at `β = 0` (`not_isCoercive_nitscheZeroPenalty_witness`).

## Main declarations

- `StabilizedStokes.innerPairBilin`, `StabilizedStokes.stokesNitschePrimalForm`,
  `StabilizedStokes.stokesGhostPenaltyForm`, `StabilizedStokes.stokesGhostPenaltyForm_zero`,
  `StabilizedStokes.stokesSkeletonPenaltyForm`, `StabilizedStokes.stokesStabilizedMixedForm`.
- `StabilizedStokes.mem_ker_stokesSkeletonPenaltyForm_iff`,
  `StabilizedStokes.isCoercive_stokesNitscheGhostForm`,
  `StabilizedStokes.existsUnique_stokesStabilizedMixed`,
  `StabilizedStokes.norm_stokesStabilizedMixed_bounds`,
  `StabilizedStokes.isCoerciveOn_kerOrth_of_finiteDimensional_psd`,
  `StabilizedStokes.satisfiesInfSupWith_bOnKerOrth_of_finiteDimensional`,
  `StabilizedStokes.existsUnique_stokesStabilizedMixed_of_disjoint_ker`.
- `StabilizedStokes.spline2Cell`, `StabilizedStokes.spline2CellDeriv`,
  `StabilizedStokes.spline2CellSymmGradOp`, `StabilizedStokes.spline2CellNormalStrainTrace`,
  `StabilizedStokes.spline2CellDirichletTrace`, `StabilizedStokes.spline2CellJumpOp`,
  `StabilizedStokes.spline2CellCouplingForm`, `StabilizedStokes.spline2CellSpuriousMode`,
  `StabilizedStokes.spline2Cell_coercive`, `StabilizedStokes.spline2Cell_unstabilized_singular`,
  `StabilizedStokes.spline2Cell_stabilized_existsUnique`,
  `StabilizedStokes.not_isCoercive_nitscheZeroPenalty_witness`.

## Source correspondence

Corresponds to the discrete weak formulation (Eqs. (45)–(46)) in
`chapters/2Dstokes.tex`,
`chapters/3Dstokes.tex`, and
`chapters/immersogeometric_formulation.tex`.

## Formalization notes

See `Papers.arxiv_2106_12347.StabilizedStokes` for the continuum Nitsche pressure boundary
coupling erratum in `2Dstokes.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12347.StabilizedStokes

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Bilinear Stabilization Forms and Nitsche–Ghost Coercivity -/

/-- Continuous bilinear pairing `x, y ↦ ⟪L₁ x, L₂ y⟫_ℝ` induced by `L₁, L₂ : X →L[ℝ] Y`. -/
@[expose] def innerPairBilin {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (L₁ L₂ : X →L[ℝ] Y) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  (innerSL ℝ (E := Y)).bilinearComp L₁ L₂

/-- Definitional unfolding of `StabilizedStokes.innerPairBilin`. -/
theorem innerPairBilin_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (L₁ L₂ : X →L[ℝ] Y) :
    innerPairBilin L₁ L₂ = (innerSL ℝ (E := Y)).bilinearComp L₁ L₂ := rfl

/-- Evaluation formula for `StabilizedStokes.innerPairBilin`. -/
@[simp, grind =]
theorem innerPairBilin_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (L₁ L₂ : X →L[ℝ] Y) (x y : X) :
    innerPairBilin L₁ L₂ x y = ⟪L₁ x, L₂ y⟫_ℝ := by
  simp [innerPairBilin_def]

section Forms

variable {V Q Hs HD : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs]
  [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]

/-- Abstract Hilbert-space Nitsche primal bilinear form:
`a(u, v) = 2 μ ⟨E u, E v⟩ - 2 μ (⟨S_D u, T_D v⟩ + ⟨S_D v, T_D u⟩) + (μ β / h) ⟨T_D u, T_D v⟩`. -/
@[expose] def stokesNitschePrimalForm (μ β h : ℝ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) : V →L[ℝ] V →L[ℝ] ℝ :=
  (2 * μ) • innerPairBilin E E -
    (2 * μ) • (innerPairBilin S_D T_D + innerPairBilin T_D S_D) +
    (μ * β / h) • innerPairBilin T_D T_D

/-- Definitional unfolding of `StabilizedStokes.stokesNitschePrimalForm`. -/
theorem stokesNitschePrimalForm_def (μ β h : ℝ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) :
    stokesNitschePrimalForm μ β h E S_D T_D =
      (2 * μ) • innerPairBilin E E -
        (2 * μ) • (innerPairBilin S_D T_D + innerPairBilin T_D S_D) +
        (μ * β / h) • innerPairBilin T_D T_D := rfl

/-- Evaluation formula for `StabilizedStokes.stokesNitschePrimalForm`. -/
@[simp, grind =]
theorem stokesNitschePrimalForm_apply (μ β h : ℝ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) (u v : V) :
    stokesNitschePrimalForm μ β h E S_D T_D u v =
      2 * μ * ⟪E u, E v⟫_ℝ - 2 * μ * (⟪S_D u, T_D v⟫_ℝ + ⟪S_D v, T_D u⟫_ℝ) +
        (μ * β / h) * ⟪T_D u, T_D v⟫_ℝ := by
  simp only [stokesNitschePrimalForm_def, add_apply, sub_apply, smul_apply, smul_eq_mul,
    innerPairBilin_apply]
  rw [real_inner_comm (T_D u) (S_D v)]

/-- Symmetry of `StabilizedStokes.stokesNitschePrimalForm`. -/
theorem stokesNitschePrimalForm_symm (μ β h : ℝ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) (u v : V) :
    stokesNitschePrimalForm μ β h E S_D T_D u v =
      stokesNitschePrimalForm μ β h E S_D T_D v u := by
  simp only [stokesNitschePrimalForm_apply, real_inner_comm (E u) (E v),
    real_inner_comm (T_D u) (T_D v)]
  ring

/-- Velocity ghost-penalty stabilization form:
`s_ghost(u, v) = ∑ F ∈ F_ghost, γ̃ μ h^(2 (k : ℤ) - 1) ⟨J_g F u, J_g F v⟩`, using integer
exponentiation so that `k = 0` yields the `h⁻¹` scaling. -/
@[expose] def stokesGhostPenaltyForm {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    (μ γTilde h : ℝ) (k : ℕ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i ∈ Fghost, (γTilde * μ * h ^ (2 * (k : ℤ) - 1)) • innerPairBilin (Jg i) (Jg i)

/-- Definitional unfolding of `StabilizedStokes.stokesGhostPenaltyForm`. -/
theorem stokesGhostPenaltyForm_def {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    (μ γTilde h : ℝ) (k : ℕ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) :
    stokesGhostPenaltyForm μ γTilde h k Fghost Jg =
      ∑ i ∈ Fghost, (γTilde * μ * h ^ (2 * (k : ℤ) - 1)) • innerPairBilin (Jg i) (Jg i) := rfl

/-- Evaluation formula for `StabilizedStokes.stokesGhostPenaltyForm`. -/
@[simp, grind =]
theorem stokesGhostPenaltyForm_apply {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    (μ γTilde h : ℝ) (k : ℕ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) (u v : V) :
    stokesGhostPenaltyForm μ γTilde h k Fghost Jg u v =
      ∑ i ∈ Fghost, (γTilde * μ * h ^ (2 * (k : ℤ) - 1)) * ⟪Jg i u, Jg i v⟫_ℝ := by
  simp [stokesGhostPenaltyForm_def, sum_apply]

/-- At polynomial degree `k = 0`, `StabilizedStokes.stokesGhostPenaltyForm` carries the
inverse-mesh-size weight `γTilde * μ * h⁻¹`. -/
theorem stokesGhostPenaltyForm_zero {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    (μ γTilde h : ℝ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) :
    stokesGhostPenaltyForm μ γTilde h 0 Fghost Jg =
      ∑ i ∈ Fghost, (γTilde * μ * h⁻¹) • innerPairBilin (Jg i) (Jg i) := by
  simp [stokesGhostPenaltyForm_def]

/-- Symmetry of `StabilizedStokes.stokesGhostPenaltyForm`. -/
theorem stokesGhostPenaltyForm_symm {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    (μ γTilde h : ℝ) (k : ℕ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) (u v : V) :
    stokesGhostPenaltyForm μ γTilde h k Fghost Jg u v =
      stokesGhostPenaltyForm μ γTilde h k Fghost Jg v u := by
  simp only [stokesGhostPenaltyForm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Positive semidefiniteness of `StabilizedStokes.stokesGhostPenaltyForm`. -/
theorem stokesGhostPenaltyForm_self_nonneg {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    {μ γTilde h : ℝ} (hμ : 0 ≤ μ) (hγ : 0 ≤ γTilde) (hh : 0 ≤ h)
    (k : ℕ) (Fghost : Finset ιg) (Jg : ∀ i, V →L[ℝ] Hg i) (u : V) :
    0 ≤ stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u := by
  rw [stokesGhostPenaltyForm_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]; positivity

/-- Pressure skeleton-penalty stabilization form:
`s_skeleton(p, q) = ∑ F ∈ F_skel, γ μ⁻¹ h^(2 k + 1) ⟨J_s F p, J_s F q⟩`. -/
@[expose] def stokesSkeletonPenaltyForm {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    (μ γ h : ℝ) (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) :
    Q →L[ℝ] Q →L[ℝ] ℝ :=
  ∑ i ∈ Fskel, (γ * μ⁻¹ * h ^ (2 * k + 1)) • innerPairBilin (Js i) (Js i)

/-- Definitional unfolding of `StabilizedStokes.stokesSkeletonPenaltyForm`. -/
theorem stokesSkeletonPenaltyForm_def {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    (μ γ h : ℝ) (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) :
    stokesSkeletonPenaltyForm μ γ h k Fskel Js =
      ∑ i ∈ Fskel, (γ * μ⁻¹ * h ^ (2 * k + 1)) • innerPairBilin (Js i) (Js i) := rfl

/-- Evaluation formula for `StabilizedStokes.stokesSkeletonPenaltyForm`. -/
@[simp, grind =]
theorem stokesSkeletonPenaltyForm_apply {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    (μ γ h : ℝ) (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) (p q : Q) :
    stokesSkeletonPenaltyForm μ γ h k Fskel Js p q =
      ∑ i ∈ Fskel, (γ * μ⁻¹ * h ^ (2 * k + 1)) * ⟪Js i p, Js i q⟫_ℝ := by
  simp [stokesSkeletonPenaltyForm_def, sum_apply]

/-- Symmetry of `StabilizedStokes.stokesSkeletonPenaltyForm`. -/
theorem stokesSkeletonPenaltyForm_symm {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    (μ γ h : ℝ) (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) (p q : Q) :
    stokesSkeletonPenaltyForm μ γ h k Fskel Js p q =
      stokesSkeletonPenaltyForm μ γ h k Fskel Js q p := by
  simp only [stokesSkeletonPenaltyForm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Positive semidefiniteness of `StabilizedStokes.stokesSkeletonPenaltyForm`. -/
theorem stokesSkeletonPenaltyForm_self_nonneg {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    {μ γ h : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) (p : Q) :
    0 ≤ stokesSkeletonPenaltyForm μ γ h k Fskel Js p p := by
  rw [stokesSkeletonPenaltyForm_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]
  have hμinv : 0 ≤ μ⁻¹ := (inv_pos.mpr hμ).le
  positivity

/-- Kernel characterization for `stokesSkeletonPenaltyForm`: for `0 < μ, γ, h`, a pressure `p`
lies in `ker s_skeleton` iff every facet jump `J_s F p` vanishes on `F ∈ F_skel`. -/
theorem mem_ker_stokesSkeletonPenaltyForm_iff {ιs : Type*} {Hsk : ιs → Type*}
    [∀ i, NormedAddCommGroup (Hsk i)] [∀ i, InnerProductSpace ℝ (Hsk i)]
    {μ γ h : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hh : 0 < h)
    (k : ℕ) (Fskel : Finset ιs) (Js : ∀ i, Q →L[ℝ] Hsk i) (p : Q) :
    p ∈ (stokesSkeletonPenaltyForm μ γ h k Fskel Js).ker ↔
      ∀ i ∈ Fskel, Js i p = 0 := by
  have hc : 0 < γ * μ⁻¹ * h ^ (2 * k + 1) := by positivity
  constructor
  · intro hp i hi
    have hdiag : stokesSkeletonPenaltyForm μ γ h k Fskel Js p p = 0 := by
      have hkp : stokesSkeletonPenaltyForm μ γ h k Fskel Js p = 0 := hp
      simp [hkp]
    rw [stokesSkeletonPenaltyForm_apply] at hdiag
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
      rw [real_inner_self_eq_norm_sq]; positivity)).mp hdiag i hi
    rw [real_inner_self_eq_norm_sq] at hterm
    rcases mul_eq_zero.mp hterm with hc0 | hnorm
    · exact absurd hc0 hc.ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro hall
    rw [LinearMap.mem_ker, coe_coe]; ext q; rw [stokesSkeletonPenaltyForm_apply, zero_apply]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, inner_zero_left, mul_zero]

/-- **Nitsche–Ghost Coercivity above the Sharp Penalty Threshold `4 * C_tr < β`**:
assuming Burman–Hansbo's ghost-stabilized trace inverse bound and discrete Korn bound, the
ghost-augmented Nitsche primal form is coercive on `V`. -/
theorem isCoercive_stokesNitscheGhostForm
    {ιg : Type*} {Hg : ιg → Type*}
    [∀ i, NormedAddCommGroup (Hg i)] [∀ i, InnerProductSpace ℝ (Hg i)]
    {μ β γTilde h C_tr c_K : ℝ} (k : ℕ) (Fghost : Finset ιg)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) (Jg : ∀ i, V →L[ℝ] Hg i)
    (hμ : 0 < μ) (hh : 0 < h) (hγ : 0 ≤ γTilde) (hCtr : 0 < C_tr) (hcK : 0 < c_K)
    (hβ : 4 * C_tr < β)
    (htrace : ∀ u : V, ‖S_D u‖ ^ 2 ≤ C_tr * h⁻¹ *
      (‖E u‖ ^ 2 + μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u))
    (hkorn : ∀ u : V, c_K * ‖u‖ ^ 2 ≤
      ‖E u‖ ^ 2 + h⁻¹ * ‖T_D u‖ ^ 2 +
        μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u) :
    IsCoercive (stokesNitschePrimalForm μ β h E S_D T_D +
      stokesGhostPenaltyForm μ γTilde h k Fghost Jg) := by
  let eps : ℝ := (1 / (2 * C_tr) + 2 / β) / 2
  have hβ_pos : 0 < β := by linarith
  have h_gap : 2 / β < 1 / (2 * C_tr) := by rw [div_lt_div_iff₀ hβ_pos (by positivity)]; linarith
  have heps_low : 2 / β < eps := by dsimp [eps]; linarith
  have heps_high : eps < 1 / (2 * C_tr) := by dsimp [eps]; linarith
  have heps_pos : 0 < eps := lt_trans (by positivity) heps_low
  let θ₁ : ℝ := μ * (1 - 2 * eps * C_tr)
  let θ₂ : ℝ := μ * (β - 2 / eps)
  have hθ₁_pos : 0 < θ₁ := mul_pos hμ (sub_pos.mpr <| by
    have := mul_lt_mul_of_pos_right heps_high (by positivity : (0 : ℝ) < 2 * C_tr)
    field_simp [hCtr.ne'] at this ⊢; linarith)
  have hθ₂_pos : 0 < θ₂ := mul_pos hμ (sub_pos.mpr <| (div_lt_iff₀ heps_pos).mpr <| by
    have := mul_lt_mul_of_pos_right heps_low hβ_pos
    field_simp [hβ_pos.ne'] at this ⊢; linarith)
  let c₀ : ℝ := min θ₁ θ₂
  have hc₀_pos : 0 < c₀ := lt_min hθ₁_pos hθ₂_pos
  refine ⟨c₀ * c_K, mul_pos hc₀_pos hcK, fun u ↦ ?_⟩
  let gnorm : ℝ := μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u
  have hgnorm_nn : 0 ≤ gnorm :=
    mul_nonneg (inv_pos.mpr hμ).le (stokesGhostPenaltyForm_self_nonneg hμ.le hγ hh.le k Fghost Jg u)
  have htrace_u : 2 * μ * eps * h * ‖S_D u‖ ^ 2 ≤
      (2 * μ * eps * C_tr) * (‖E u‖ ^ 2 + gnorm) := by
    have h1 := mul_le_mul_of_nonneg_left (htrace u) (by positivity : 0 ≤ 2 * μ * eps * h)
    calc 2 * μ * eps * h * ‖S_D u‖ ^ 2
        ≤ 2 * μ * eps * h * (C_tr * h⁻¹ * (‖E u‖ ^ 2 + gnorm)) := h1
      _ = (2 * μ * eps * C_tr) * (‖E u‖ ^ 2 + gnorm) := by field_simp [hh.ne']
  have hcs : |4 * μ * ⟪S_D u, T_D u⟫_ℝ| ≤
      2 * μ * eps * h * ‖S_D u‖ ^ 2 + (2 * μ / (eps * h)) * ‖T_D u‖ ^ 2 := by
    have hyoung : 4 * μ * (‖S_D u‖ * ‖T_D u‖) ≤
        2 * μ * eps * h * ‖S_D u‖ ^ 2 + (2 * μ / (eps * h)) * ‖T_D u‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (2 * μ * eps * h) * ‖S_D u‖ -
          Real.sqrt (2 * μ / (eps * h)) * ‖T_D u‖) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (2 * μ * eps * h) * Real.sqrt (2 * μ / (eps * h)) = 2 * μ := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : (2 * μ * eps * h) * (2 * μ / (eps * h)) = (2 * μ) ^ 2 := by
          field_simp [heps_pos.ne', hh.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      have hsq1 : Real.sqrt (2 * μ * eps * h) ^ 2 = 2 * μ * eps * h :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (2 * μ / (eps * h)) ^ 2 = 2 * μ / (eps * h) :=
        Real.sq_sqrt (by positivity)
      rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2] at hsq
      have hmid : 2 * (Real.sqrt (2 * μ * eps * h) * ‖S_D u‖) *
          (Real.sqrt (2 * μ / (eps * h)) * ‖T_D u‖) =
          2 * (Real.sqrt (2 * μ * eps * h) * Real.sqrt (2 * μ / (eps * h))) *
            (‖S_D u‖ * ‖T_D u‖) := by ring
      rw [hmid, hprod] at hsq
      linarith
    calc |4 * μ * ⟪S_D u, T_D u⟫_ℝ|
        = 4 * μ * |⟪S_D u, T_D u⟫_ℝ| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 4 * μ * (‖S_D u‖ * ‖T_D u‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * μ * eps * h * ‖S_D u‖ ^ 2 + (2 * μ / (eps * h)) * ‖T_D u‖ ^ 2 := hyoung
  have hcross_le : 4 * μ * ⟪S_D u, T_D u⟫_ℝ ≤
      (2 * μ * eps * C_tr) * (‖E u‖ ^ 2 + gnorm) + (2 * μ / (eps * h)) * ‖T_D u‖ ^ 2 :=
    (le_abs_self _).trans (hcs.trans (by linarith))
  have hdiag : (stokesNitschePrimalForm μ β h E S_D T_D +
      stokesGhostPenaltyForm μ γTilde h k Fghost Jg) u u =
      2 * μ * ‖E u‖ ^ 2 - 4 * μ * ⟪S_D u, T_D u⟫_ℝ +
        (μ * β / h) * ‖T_D u‖ ^ 2 + μ * gnorm := by
    simp only [add_apply, stokesNitschePrimalForm_apply, real_inner_self_eq_norm_sq, gnorm]
    have hmul : μ * (μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u) =
        stokesGhostPenaltyForm μ γTilde h k Fghost Jg u u := by field_simp [hμ.ne']
    rw [hmul]; ring
  have hlower : θ₁ * (‖E u‖ ^ 2 + gnorm) + θ₂ * (h⁻¹ * ‖T_D u‖ ^ 2) ≤
      (stokesNitschePrimalForm μ β h E S_D T_D +
        stokesGhostPenaltyForm μ γTilde h k Fghost Jg) u u := by
    rw [hdiag]
    have hcoeff1 : μ * gnorm - (2 * μ * eps * C_tr) * gnorm = θ₁ * gnorm := by dsimp [θ₁]; ring
    have hcoeff2 : 2 * μ * ‖E u‖ ^ 2 - (2 * μ * eps * C_tr) * ‖E u‖ ^ 2 ≥ θ₁ * ‖E u‖ ^ 2 := by
      have hge : 0 ≤ μ * ‖E u‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
      dsimp [θ₁]; linarith
    have hcoeff3 : (μ * β / h) * ‖T_D u‖ ^ 2 - (2 * μ / (eps * h)) * ‖T_D u‖ ^ 2 =
        θ₂ * (h⁻¹ * ‖T_D u‖ ^ 2) := by
      dsimp [θ₂]; field_simp [hh.ne', heps_pos.ne']
    linarith [hcross_le]
  calc c₀ * c_K * ‖u‖ * ‖u‖
      = c₀ * (c_K * ‖u‖ ^ 2) := by ring
    _ ≤ c₀ * (‖E u‖ ^ 2 + h⁻¹ * ‖T_D u‖ ^ 2 + gnorm) :=
        mul_le_mul_of_nonneg_left (hkorn u) hc₀_pos.le
    _ = c₀ * (‖E u‖ ^ 2 + gnorm) + c₀ * (h⁻¹ * ‖T_D u‖ ^ 2) := by ring
    _ ≤ θ₁ * (‖E u‖ ^ 2 + gnorm) + θ₂ * (h⁻¹ * ‖T_D u‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (sq_nonneg _) hgnorm_nn))
          (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (mul_nonneg (inv_pos.mpr hh).le (sq_nonneg _)))
    _ ≤ (stokesNitschePrimalForm μ β h E S_D T_D +
          stokesGhostPenaltyForm μ γTilde h k Fghost Jg) u u := hlower

/-! ### 2. Boffi–Brezzi–Fortin and Coarse-Kernel Well-Posedness -/

/-- Stabilized mixed Nitsche–ghost–skeleton Stokes bilinear form on `WithLp 2 (V × Q)`. -/
@[expose] def stokesStabilizedMixedForm (a_h : V →L[ℝ] V →L[ℝ] ℝ)
    (b_h : Q →L[ℝ] V →L[ℝ] ℝ) (s_skel : Q →L[ℝ] Q →L[ℝ] ℝ) :
    WithLp 2 (V × Q) →L[ℝ] WithLp 2 (V × Q) →L[ℝ] ℝ :=
  perturbedSaddleForm a_h b_h s_skel 1

/-- Definitional unfolding of `StabilizedStokes.stokesStabilizedMixedForm`. -/
theorem stokesStabilizedMixedForm_def (a_h : V →L[ℝ] V →L[ℝ] ℝ)
    (b_h : Q →L[ℝ] V →L[ℝ] ℝ) (s_skel : Q →L[ℝ] Q →L[ℝ] ℝ) :
    stokesStabilizedMixedForm a_h b_h s_skel = perturbedSaddleForm a_h b_h s_skel 1 := rfl

/-- Evaluation formula for `StabilizedStokes.stokesStabilizedMixedForm`. -/
@[simp, grind =]
theorem stokesStabilizedMixedForm_apply (a_h : V →L[ℝ] V →L[ℝ] ℝ)
    (b_h : Q →L[ℝ] V →L[ℝ] ℝ) (s_skel : Q →L[ℝ] Q →L[ℝ] ℝ) (x y : WithLp 2 (V × Q)) :
    stokesStabilizedMixedForm a_h b_h s_skel x y =
      a_h x.fst y.fst + b_h x.snd y.fst + b_h y.snd x.fst - s_skel x.snd y.snd := by
  simp [stokesStabilizedMixedForm_def]

/-- **Well-Posedness of the Stabilized Mixed Stokes Problem (Boffi–Brezzi–Fortin Form)**. -/
theorem existsUnique_stokesStabilizedMixed [CompleteSpace V] [CompleteSpace Q]
    {a_h : V →L[ℝ] V →L[ℝ] ℝ} {b_h : Q →L[ℝ] V →L[ℝ] ℝ} {s_skel : Q →L[ℝ] Q →L[ℝ] ℝ}
    {α β δ : ℝ}
    (ha_sym : ∀ u v : V, a_h u v = a_h v u)
    (hα : 0 < α) (ha_coer : ∀ u : V, α * ‖u‖ ^ 2 ≤ a_h u u)
    (hd_sym : ∀ p q : Q, s_skel p q = s_skel q p)
    (hd_psd : ∀ p : Q, 0 ≤ s_skel p p)
    (hδ : 0 < δ) (hd_coer : ∀ p₀ ∈ b_h.ker, δ * ‖p₀‖ ^ 2 ≤ s_skel p₀ p₀)
    (hb : b_h.bOnKerOrth.SatisfiesInfSupWith β)
    (l : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q,
      (∀ v : V, a_h up.1 v + b_h up.2 v = l v) ∧
      (∀ q : Q, b_h q up.1 - s_skel up.2 q = -g q) := by
  have hMa : 0 < max ‖a_h‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMd : 0 < max ‖s_skel‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_bdd : ∀ u₁ u₂ : V, |a_h u₁ u₂| ≤ max ‖a_h‖ 1 * ‖u₁‖ * ‖u₂‖ := fun u₁ u₂ ↦
    (a_h.le_opNorm₂ u₁ u₂).trans (by gcongr; exact le_max_left _ _)
  have hd_bdd : ∀ p₁ p₂ : Q, |s_skel p₁ p₂| ≤ max ‖s_skel‖ 1 * ‖p₁‖ * ‖p₂‖ := fun p₁ p₂ ↦
    (s_skel.le_opNorm₂ p₁ p₂).trans (by gcongr; exact le_max_left _ _)
  simpa only [one_mul, neg_mul] using existsUnique_perturbedSaddle ha_sym hα ha_coer hMa ha_bdd
    hd_sym hd_psd hMd hd_bdd hδ hd_coer hb zero_lt_one l g

/-- **Sharp Boffi–Brezzi–Fortin Stability Bounds for the Stabilized Mixed Stokes System**. -/
theorem norm_stokesStabilizedMixed_bounds [CompleteSpace V] [CompleteSpace Q]
    {a_h : V →L[ℝ] V →L[ℝ] ℝ} {b_h : Q →L[ℝ] V →L[ℝ] ℝ} {s_skel : Q →L[ℝ] Q →L[ℝ] ℝ}
    {α β δ : ℝ}
    (ha_sym : ∀ u v : V, a_h u v = a_h v u)
    (hα : 0 < α) (ha_coer : ∀ u : V, α * ‖u‖ ^ 2 ≤ a_h u u)
    (hd_sym : ∀ p q : Q, s_skel p q = s_skel q p)
    (hd_psd : ∀ p : Q, 0 ≤ s_skel p p)
    (hδ : 0 < δ) (hd_coer : ∀ p₀ ∈ b_h.ker, δ * ‖p₀‖ ^ 2 ≤ s_skel p₀ p₀)
    (hb : b_h.bOnKerOrth.SatisfiesInfSupWith β)
    {l : StrongDual ℝ V} {u : V} {p : Q}
    (h1 : ∀ v : V, a_h u v + b_h p v = l v)
    (h2 : ∀ q : Q, b_h q u - s_skel p q = 0) :
    let p₀ : b_h.ker := b_h.ker.orthogonalProjectionOnto p
    let p₁ : b_h.kerᗮ := b_h.kerᗮ.orthogonalProjectionOnto p
    let M_a := max ‖a_h‖ 1
    let M_d := max ‖s_skel‖ 1
    ‖u‖ ≤ α⁻¹ * ‖l‖ ∧
      ‖p₀‖ ≤ β⁻¹ * (M_d / δ) * (1 + M_a / α) * ‖l‖ ∧
      ‖p₁‖ ≤ β⁻¹ * (1 + M_a / α) * ‖l‖ := by
  have hMa : 0 < max ‖a_h‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMd : 0 < max ‖s_skel‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_bdd : ∀ u₁ u₂ : V, |a_h u₁ u₂| ≤ max ‖a_h‖ 1 * ‖u₁‖ * ‖u₂‖ := fun u₁ u₂ ↦
    (a_h.le_opNorm₂ u₁ u₂).trans (by gcongr; exact le_max_left _ _)
  have hd_bdd : ∀ p₁ p₂ : Q, |s_skel p₁ p₂| ≤ max ‖s_skel‖ 1 * ‖p₁‖ * ‖p₂‖ := fun p₁ p₂ ↦
    (s_skel.le_opNorm₂ p₁ p₂).trans (by gcongr; exact le_max_left _ _)
  have h2' : ∀ q : Q, b_h q u - 1 * s_skel p q = -(1 : ℝ) * (0 : StrongDual ℝ Q) q := fun q ↦ by
    simpa only [one_mul, zero_apply, mul_zero, neg_zero] using h2 q
  have hbds := norm_perturbedSaddle_bounds ha_sym hα ha_coer hMa ha_bdd hd_sym hd_psd hMd hd_bdd
    hδ hd_coer hb zero_lt_one h1 h2'
  have hzc1 : (0 : StrongDual ℝ Q).comp b_h.ker.subtypeL = 0 := by ext; simp
  have hzc2 : (0 : StrongDual ℝ Q).comp b_h.kerᗮ.subtypeL = 0 := by ext; simp
  have hn1 : ‖(0 : StrongDual ℝ b_h.ker)‖ = 0 := norm_zero
  have hn2 : ‖(0 : StrongDual ℝ b_h.kerᗮ)‖ = 0 := norm_zero
  rw [hzc1, hzc2] at hbds
  dsimp only at hbds
  rw [hn1, hn2] at hbds
  simpa only [mul_zero, add_zero] using hbds

end Forms

section FiniteDimensionalCoarseKernel

variable {V Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Q] in
private lemma eq_zero_of_psd_symm_self_eq_zero {d : Q →L[ℝ] Q →L[ℝ] ℝ}
    (hd_sym : ∀ p q : Q, d p q = d q p) (hd_psd : ∀ p : Q, 0 ≤ d p p)
    {p : Q} (hp : p ∈ d.kerᗮ) (hdiag : d p p = 0) : p = 0 := by
  have hker : p ∈ d.ker := by
    rw [LinearMap.mem_ker, coe_coe]; ext q; rw [zero_apply]; by_contra hne
    let t : ℝ := -(d p q) / (d q q + 1)
    have hden : 0 < d q q + 1 := by linarith [hd_psd q]
    have hquad : 0 ≤ d (p + t • q) (p + t • q) := hd_psd (p + t • q)
    have hexpand : d (p + t • q) (p + t • q) = 2 * t * d p q + t ^ 2 * d q q := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hd_sym q p, hdiag]; ring
    have hval : 2 * t * d p q + t ^ 2 * d q q =
        -((d p q) ^ 2 * (d q q + 2)) / (d q q + 1) ^ 2 := by
      dsimp [t]; field_simp [hden.ne']; ring
    have hneg : -((d p q) ^ 2 * (d q q + 2)) / (d q q + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (mul_pos (sq_pos_iff.mpr hne)
        (by linarith [hd_psd q]))) (sq_pos_of_pos hden)
    linarith
  have hbot : p ∈ d.ker ⊓ d.kerᗮ := ⟨hker, hp⟩
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot

/-- In finite dimensions, every symmetric positive semidefinite continuous bilinear form `d` is
strictly coercive on `d.kerᗮ`. -/
theorem isCoerciveOn_kerOrth_of_finiteDimensional_psd {d : Q →L[ℝ] Q →L[ℝ] ℝ}
    (hd_sym : ∀ p q : Q, d p q = d q p) (hd_psd : ∀ p : Q, 0 ≤ d p p) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ p ∈ d.kerᗮ, δ₀ * ‖p‖ ^ 2 ≤ d p p := by
  by_cases hnt : Nontrivial d.kerᗮ
  · obtain ⟨w, hw0⟩ := exists_ne (0 : d.kerᗮ)
    let u₀ : d.kerᗮ := ‖w‖⁻¹ • w
    have hu₀_mem : u₀ ∈ sphere (0 : d.kerᗮ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    let f : d.kerᗮ → ℝ := fun u ↦ d u.1 u.1
    have hf_cont : Continuous f := d.isBoundedBilinearMap.continuous.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
    obtain ⟨uMin, huMin_mem, huMin_le⟩ :=
      (isCompact_sphere (0 : d.kerᗮ) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩ hf_cont.continuousOn
    have huMin_ne : uMin.1 ≠ 0 := fun h0 ↦ by
      have h1 : ‖uMin‖ = 1 := mem_sphere_zero_iff_norm.mp huMin_mem
      have h2 : uMin = 0 := Subtype.ext h0
      rw [h2, norm_zero] at h1; exact zero_ne_one h1
    have hδ_pos : 0 < f uMin := lt_of_le_of_ne (hd_psd uMin.1) fun h0 ↦
      huMin_ne (eq_zero_of_psd_symm_self_eq_zero hd_sym hd_psd uMin.2 h0.symm)
    refine ⟨f uMin, hδ_pos, fun p hp ↦ ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let q : d.kerᗮ := ‖p‖⁻¹ • ⟨p, hp⟩
      have hq_mem : q ∈ sphere (0 : d.kerᗮ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_norm.le),
          show ‖(⟨p, hp⟩ : d.kerᗮ)‖ = ‖p‖ from rfl, inv_mul_cancel₀ hp_norm.ne']
      have hle : f uMin ≤ f q := huMin_le hq_mem
      have hq_val : f q = (‖p‖ ^ 2)⁻¹ * d p p := by
        change d (‖p‖⁻¹ • p) (‖p‖⁻¹ • p) = _
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      rw [hq_val, le_inv_mul_iff₀ (sq_pos_of_pos hp_norm)] at hle
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_pos, fun p hp ↦ ?_⟩
    have hp0 : p = 0 := congr_arg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : d.kerᗮ) 0)
    simp [hp0]

omit [FiniteDimensional ℝ V] in
/-- In finite dimensions, every `b : Q →L[ℝ] V →L[ℝ] ℝ` satisfies
`b.bOnKerOrth.SatisfiesInfSupWith β` for some `β > 0`. -/
theorem satisfiesInfSupWith_bOnKerOrth_of_finiteDimensional (b : Q →L[ℝ] V →L[ℝ] ℝ) :
    ∃ β : ℝ, b.bOnKerOrth.SatisfiesInfSupWith β := by
  by_cases hnt : Nontrivial b.kerᗮ
  · obtain ⟨w, hw0⟩ := exists_ne (0 : b.kerᗮ)
    let u₀ : b.kerᗮ := ‖w‖⁻¹ • w
    have hu₀_mem : u₀ ∈ sphere (0 : b.kerᗮ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    obtain ⟨uMin, huMin_mem, huMin_le⟩ := (isCompact_sphere (0 : b.kerᗮ) 1).exists_isMinOn
      ⟨u₀, hu₀_mem⟩ b.bOnKerOrth.continuous.norm.continuousOn
    have huMin_ne : uMin.1 ≠ 0 := fun h0 ↦ by
      have h1 : ‖uMin‖ = 1 := mem_sphere_zero_iff_norm.mp huMin_mem
      have h2 : uMin = 0 := Subtype.ext h0
      rw [h2, norm_zero] at h1; exact zero_ne_one h1
    have hβ_pos : 0 < ‖b.bOnKerOrth uMin‖ := norm_pos_iff.mpr fun h0 ↦ huMin_ne <| by
      have hker : uMin.1 ∈ b.ker := by
        rw [LinearMap.mem_ker, coe_coe]; ext v
        simpa [bOnKerOrth_apply] using congr($h0 v)
      have hbot : uMin.1 ∈ b.ker ⊓ b.kerᗮ := ⟨hker, uMin.2⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    refine ⟨‖b.bOnKerOrth uMin‖, ?_⟩
    rw [satisfiesInfSupWith_iff]
    refine ⟨hβ_pos, fun u ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle : ‖b.bOnKerOrth uMin‖ ≤ ‖b.bOnKerOrth (‖u‖⁻¹ • u)‖ :=
        huMin_le (show ‖u‖⁻¹ • u ∈ sphere (0 : b.kerᗮ) 1 by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le),
            inv_mul_cancel₀ hu_norm.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_norm.le),
        le_inv_mul_iff₀ hu_norm] at hle
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, ?_⟩
    rw [satisfiesInfSupWith_iff]
    refine ⟨one_pos, fun u ↦ ?_⟩
    simp [Subsingleton.elim u 0]

/-- **Equal-Order Coarse-Kernel Stabilization Theorem**:
on finite-dimensional real inner product spaces `V, Q`, if `a_h` is symmetric coercive, `s_skel` is
symmetric positive semidefinite, and `b_h.ker ⊓ s_skel.ker = ⊥`, then the stabilized mixed system
is uniquely solvable for every `(l, g)`. -/
theorem existsUnique_stokesStabilizedMixed_of_disjoint_ker
    {a_h : V →L[ℝ] V →L[ℝ] ℝ} {b_h : Q →L[ℝ] V →L[ℝ] ℝ} {s_skel : Q →L[ℝ] Q →L[ℝ] ℝ}
    {α : ℝ} (ha_sym : ∀ u v : V, a_h u v = a_h v u)
    (hα : 0 < α) (ha_coer : ∀ u : V, α * ‖u‖ ^ 2 ≤ a_h u u)
    (hd_sym : ∀ p q : Q, s_skel p q = s_skel q p)
    (hd_psd : ∀ p : Q, 0 ≤ s_skel p p)
    (hdisj : b_h.ker ⊓ s_skel.ker = ⊥)
    (l : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q,
      (∀ v : V, a_h up.1 v + b_h up.2 v = l v) ∧
      (∀ q : Q, b_h q up.1 - s_skel up.2 q = -g q) := by
  obtain ⟨δ₀, hδ₀, hd_orth⟩ := isCoerciveOn_kerOrth_of_finiteDimensional_psd hd_sym hd_psd
  obtain ⟨ξ, hξ_pos, -, hangle⟩ :=
    exists_norm_sub_starProjection_ge b_h.ker s_skel.ker b_h.isClosed_ker hdisj
  obtain ⟨β, hb⟩ := satisfiesInfSupWith_bOnKerOrth_of_finiteDimensional b_h
  have hd_coer : ∀ p₀ ∈ b_h.ker, (δ₀ * ξ ^ 2) * ‖p₀‖ ^ 2 ≤ s_skel p₀ p₀ := fun p₀ hp₀ ↦ by
    let π := s_skel.ker.starProjection p₀
    let r := p₀ - π
    have hπ_zero : s_skel π = 0 := s_skel.ker.starProjection_apply_mem p₀
    have hs_eq : s_skel p₀ p₀ = s_skel r r := by
      have hp₀_eq : p₀ = r + π := (sub_add_cancel p₀ π).symm
      calc s_skel p₀ p₀ = s_skel (r + π) (r + π) := by rw [hp₀_eq]
        _ = s_skel r r + s_skel r π + (s_skel π r + s_skel π π) := by
            simp only [map_add, add_apply]; ring
        _ = s_skel r r := by
            simp only [hπ_zero, zero_apply, add_zero]
            rw [hd_sym r π, hπ_zero, zero_apply, add_zero]
    have hr_sq : ξ ^ 2 * ‖p₀‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      have := mul_self_le_mul_self (mul_nonneg hξ_pos.le (norm_nonneg p₀)) (hangle p₀ hp₀)
      linarith [sq (ξ * ‖p₀‖), sq ‖r‖]
    calc (δ₀ * ξ ^ 2) * ‖p₀‖ ^ 2
        = δ₀ * (ξ ^ 2 * ‖p₀‖ ^ 2) := by ring
      _ ≤ δ₀ * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_left hr_sq hδ₀.le
      _ ≤ s_skel r r := hd_orth r (s_skel.ker.sub_starProjection_mem_orthogonal p₀)
      _ = s_skel p₀ p₀ := hs_eq.symm
  exact existsUnique_stokesStabilizedMixed ha_sym hα ha_coer hd_sym hd_psd
    (mul_pos hδ₀ (sq_pos_of_pos hξ_pos)) hd_coer hb l g

end FiniteDimensionalCoarseKernel

/-! ### 3. Concrete Two-Cell Equal-Order `k = 2` `C¹`-Spline Joint Witness -/

section SplineTwoCellWitness

/-- Piecewise quadratic `C¹` spline on `[0, 2 h]` with interior knot `x = h`:
`s(x) = c₀ + c₁ x + c₂ x² + c₃ max(0, x - h)²`. -/
@[expose] def spline2Cell (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) : ℝ :=
  c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * (max 0 (x - h)) ^ 2

/-- Definitional unfolding of `StabilizedStokes.spline2Cell`. -/
theorem spline2Cell_def (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    spline2Cell h c x = c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * (max 0 (x - h)) ^ 2 := rfl

/-- First derivative `s'(x) = c₁ + 2 c₂ x + 2 c₃ max(0, x - h)` of `spline2Cell`. -/
@[expose] def spline2CellDeriv (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) : ℝ :=
  c 1 + 2 * c 2 * x + 2 * c 3 * max 0 (x - h)

/-- Definitional unfolding of `StabilizedStokes.spline2CellDeriv`. -/
theorem spline2CellDeriv_def (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    spline2CellDeriv h c x = c 1 + 2 * c 2 * x + 2 * c 3 * max 0 (x - h) := rfl

private lemma hasDerivAt_term (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x := by
  simpa using ((hasDerivAt_id x).pow n).const_mul a

private lemma hasDerivAt_sub_term (h a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * (t - h) ^ n) (a * ((n : ℝ) * (x - h) ^ (n - 1))) x := by
  simpa using (((hasDerivAt_id x).sub_const h).pow n).const_mul a

private lemma hasDerivAt_max_zero_sub_sq (h x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 (t - h)) ^ 2) (2 * max 0 (x - h)) x := by
  rcases lt_trichotomy x h with hlt | heq | hgt
  · have hev : (fun t : ℝ ↦ (max 0 (t - h)) ^ 2) =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      have hle : t - h ≤ 0 := sub_nonpos.mpr ht.le
      simp [max_eq_left hle]
    rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · subst heq
    rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto]
    have htend : Tendsto (fun t : ℝ ↦ ‖t - x‖) (𝓝 x) (𝓝 0) :=
      (continuous_id.sub continuous_const).norm.tendsto' x 0 (by simp)
    refine squeeze_zero_norm' ?_ htend
    filter_upwards with t
    simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, Real.norm_eq_abs]
    by_cases htx : t = x
    · subst htx; simp
    · by_cases hth : 0 ≤ t - x
      · have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
        rw [max_eq_right hth]
        simp only [mul_zero, sub_zero, abs_mul, abs_abs, sq, ← mul_assoc,
          inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul, le_refl]
      · simp [max_eq_left (not_le.mp hth).le]
  · have hev : (fun t : ℝ ↦ (max 0 (t - h)) ^ 2) =ᶠ[𝓝 x] fun t ↦ 1 * (t - h) ^ 2 := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [max_eq_right (sub_nonneg.mpr ht.le), one_mul]
    rw [max_eq_right (sub_nonneg.mpr hgt.le)]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 * (t - h) ^ 2) (2 * (x - h)) x := by
      convert hasDerivAt_sub_term h 1 2 x using 1; ring
    exact hd.congr_of_eventuallyEq hev

/-- Everywhere `C¹` differentiability of `spline2Cell`: its derivative is `spline2CellDeriv`. -/
theorem hasDerivAt_spline2Cell (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    HasDerivAt (spline2Cell h c) (spline2CellDeriv h c x) x := by
  have hd0 := hasDerivAt_const x (c 0)
  have hd1 := hasDerivAt_term (c 1) 1 x
  have hd2 := hasDerivAt_term (c 2) 2 x
  have hd3 := (hasDerivAt_max_zero_sub_sq h x).const_mul (c 3)
  convert ((hd0.add hd1).add hd2).add hd3 using 1
  · ext t; rw [spline2Cell_def]; simp only [Pi.add_apply, sub_eq_neg_add]; ring
  · rw [spline2CellDeriv_def]; ring

/-- Coordinate-space Legendre evaluation map underlying `spline2CellSymmGradOp`. -/
def spline2CellSymmGradFun (h : ℝ) (c : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 10) :=
  let α₀ := c 0
  let α₁ := c 1 * h
  let α₂ := c 2 * h ^ 2
  let β₀ := c 0 + c 1 * h + c 2 * h ^ 2
  let β₁ := c 1 * h + 2 * c 2 * h ^ 2
  let β₂ := (c 2 + c 3) * h ^ 2
  let rs := Real.sqrt (h / 6)
  let rd := Real.sqrt (1 / (30 * h))
  !₂[
    rs * (α₀ + α₁ / 2 + α₂ / 3),
    rs / Real.sqrt 12 * (α₁ + α₂),
    rs / Real.sqrt 180 * α₂,
    rs * (β₀ + β₁ / 2 + β₂ / 3),
    rs / Real.sqrt 12 * (β₁ + β₂),
    rs / Real.sqrt 180 * β₂,
    rd * (α₁ + α₂),
    rd / Real.sqrt 3 * α₂,
    rd * (β₁ + β₂),
    rd / Real.sqrt 3 * β₂
  ]

/-- Exact `L²((0, 2 h) × (0, 1))` symmetric-gradient representation operator `E` for the 2-cell
`C¹`-spline velocity `u^h(c)(x, y) = (spline2Cell h c x * y * (1 - y), 0)`. -/
def spline2CellSymmGradOp (h : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
  LinearMap.toContinuousLinearMap
    { toFun := spline2CellSymmGradFun h
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> simp [spline2CellSymmGradFun] <;> ring
      map_smul' := fun r a ↦ by
        ext i; fin_cases i <;> simp [spline2CellSymmGradFun] <;> ring }

/-- Exact `L²({0} × (0, 1))` normal-strain trace `(∇^s u^h) n` on the left boundary. -/
def spline2CellNormalStrainTrace :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ !₂[-c 1 / Real.sqrt 30, -c 0 / Real.sqrt 12]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> (simp; ring) }

/-- Exact `L²({0} × (0, 1))` Dirichlet velocity trace `u^h` on the left boundary. -/
def spline2CellDirichletTrace :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ !₂[c 0 / Real.sqrt 30, 0]
      map_add' := fun a b ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r a ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }

/-- Second-order normal derivative facet jump `⟦∂_x² ·⟧_{x=h} = 2 c₃` across `{h} × (0, 1)`. -/
def spline2CellJumpOp : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ 2 * c 3
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun r a ↦ by simp; ring }

private lemma spline2Cell_norm_sq_symmGrad {h : ℝ} (hh : 0 < h) (c : EuclideanSpace ℝ (Fin 4)) :
    ‖spline2CellSymmGradOp h c‖ ^ 2 =
      ∫ x in (0 : ℝ)..(2 * h),
        ((1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 + (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2) := by
  let α₀ := c 0
  let α₁ := c 1 * h
  let α₂ := c 2 * h ^ 2
  let β₀ := c 0 + c 1 * h + c 2 * h ^ 2
  let β₁ := c 1 * h + 2 * c 2 * h ^ 2
  let β₂ := (c 2 + c 3) * h ^ 2
  have hnorm : ‖spline2CellSymmGradOp h c‖ ^ 2 =
      (h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 + (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180 +
        (β₀ + β₁ / 2 + β₂ / 3) ^ 2 + (β₁ + β₂) ^ 2 / 12 + β₂ ^ 2 / 180) +
      (1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3 + (β₁ + β₂) ^ 2 + β₂ ^ 2 / 3) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spline2CellSymmGradOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, spline2CellSymmGradFun, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Real.norm_eq_abs, sq_abs]
    have h1 : Real.sqrt (h / 6) ^ 2 = h / 6 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 / (30 * h)) ^ 2 = 1 / (30 * h) := Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have h180 : Real.sqrt 180 ^ 2 = 180 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [mul_pow, div_pow, h1, h2, h12, h180, h3]
    ring
  have hint_left : ∫ x in (0 : ℝ)..h,
      ((1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 + (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2) =
      (h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 + (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180) +
        (1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3) := by
    let F : ℝ → ℝ := fun x ↦
      (1 / 30 : ℝ) * (c 1 ^ 2 * x + 2 * c 1 * c 2 * x ^ 2 + (4 / 3 : ℝ) * c 2 ^ 2 * x ^ 3) +
      (1 / 6 : ℝ) * (c 0 ^ 2 * x + c 0 * c 1 * x ^ 2 + (c 1 ^ 2 + 2 * c 0 * c 2) * x ^ 3 / 3 +
        c 1 * c 2 * x ^ 4 / 2 + c 2 ^ 2 * x ^ 5 / 5)
    have hcongr : Set.EqOn
        (fun x ↦ (1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 +
          (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2)
        (fun x ↦ (1 / 30 : ℝ) * (c 1 + 2 * c 2 * x) ^ 2 +
          (1 / 6 : ℝ) * (c 0 + c 1 * x + c 2 * x ^ 2) ^ 2) (Set.uIcc 0 h) := by
      intro x hx
      rw [Set.uIcc_of_le hh.le, Set.mem_Icc] at hx
      simp [spline2Cell, spline2CellDeriv, max_eq_left (sub_nonpos.mpr hx.2)]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ Set.uIcc 0 h, HasDerivAt F
        ((1 / 30 : ℝ) * (c 1 + 2 * c 2 * x) ^ 2 +
          (1 / 6 : ℝ) * (c 0 + c 1 * x + c 2 * x ^ 2) ^ 2) x := fun x _ ↦ by
      have hp1 := (hasDerivAt_term (c 1 ^ 2) 1 x).add
        ((hasDerivAt_term (2 * c 1 * c 2) 2 x).add (hasDerivAt_term ((4 / 3 : ℝ) * c 2 ^ 2) 3 x))
      have hp2 := (((((hasDerivAt_term (c 0 ^ 2) 1 x).add
        (hasDerivAt_term (c 0 * c 1) 2 x)).add
        (hasDerivAt_term ((c 1 ^ 2 + 2 * c 0 * c 2) / 3) 3 x)).add
        (hasDerivAt_term (c 1 * c 2 / 2) 4 x)).add
        (hasDerivAt_term (c 2 ^ 2 / 5) 5 x))
      convert (hp1.const_mul (1 / 30 : ℝ)).add (hp2.const_mul (1 / 6 : ℝ)) using 1
      · ext t; dsimp [F]; ring
      · ring
    have hint : IntervalIntegrable (fun x ↦ (1 / 30 : ℝ) * (c 1 + 2 * c 2 * x) ^ 2 +
        (1 / 6 : ℝ) * (c 0 + c 1 * x + c 2 * x ^ 2) ^ 2) volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F, α₀, α₁, α₂]
    field_simp [hh.ne']; ring
  have hint_right : ∫ x in h..(2 * h),
      ((1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 + (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2) =
      (h / 6) * ((β₀ + β₁ / 2 + β₂ / 3) ^ 2 + (β₁ + β₂) ^ 2 / 12 + β₂ ^ 2 / 180) +
        (1 / (30 * h)) * ((β₁ + β₂) ^ 2 + β₂ ^ 2 / 3) := by
    let G : ℝ → ℝ := fun t ↦
      (1 / 30 : ℝ) * (β₁ ^ 2 / h ^ 2 * t + 2 * (β₁ / h) * (β₂ / h ^ 2) * t ^ 2 +
        (4 / 3 : ℝ) * (β₂ / h ^ 2) ^ 2 * t ^ 3) +
      (1 / 6 : ℝ) * (β₀ ^ 2 * t + β₀ * (β₁ / h) * t ^ 2 +
        ((β₁ / h) ^ 2 + 2 * β₀ * (β₂ / h ^ 2)) * t ^ 3 / 3 +
        (β₁ / h) * (β₂ / h ^ 2) * t ^ 4 / 2 + (β₂ / h ^ 2) ^ 2 * t ^ 5 / 5)
    have hcongr : Set.EqOn
        (fun x ↦ (1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 +
          (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2)
        (fun x ↦ (1 / 30 : ℝ) * (β₁ / h + 2 * (β₂ / h ^ 2) * (x - h)) ^ 2 +
          (1 / 6 : ℝ) * (β₀ + (β₁ / h) * (x - h) + (β₂ / h ^ 2) * (x - h) ^ 2) ^ 2)
        (Set.uIcc h (2 * h)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
      have hmax : max 0 (x - h) = x - h := max_eq_right (sub_nonneg.mpr hx.1)
      simp only [spline2Cell, spline2CellDeriv, hmax, β₀, β₁, β₂]
      field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ Set.uIcc h (2 * h), HasDerivAt (fun t ↦ G (t - h))
        ((1 / 30 : ℝ) * (β₁ / h + 2 * (β₂ / h ^ 2) * (x - h)) ^ 2 +
          (1 / 6 : ℝ) * (β₀ + (β₁ / h) * (x - h) + (β₂ / h ^ 2) * (x - h) ^ 2) ^ 2) x := by
      intro x _
      have hp1 := (hasDerivAt_sub_term h (β₁ ^ 2 / h ^ 2) 1 x).add
        ((hasDerivAt_sub_term h (2 * (β₁ / h) * (β₂ / h ^ 2)) 2 x).add
          (hasDerivAt_sub_term h ((4 / 3 : ℝ) * (β₂ / h ^ 2) ^ 2) 3 x))
      have hp2 := (((((hasDerivAt_sub_term h (β₀ ^ 2) 1 x).add
        (hasDerivAt_sub_term h (β₀ * (β₁ / h)) 2 x)).add
        (hasDerivAt_sub_term h (((β₁ / h) ^ 2 + 2 * β₀ * (β₂ / h ^ 2)) / 3) 3 x)).add
        (hasDerivAt_sub_term h ((β₁ / h) * (β₂ / h ^ 2) / 2) 4 x)).add
        (hasDerivAt_sub_term h ((β₂ / h ^ 2) ^ 2 / 5) 5 x))
      convert (hp1.const_mul (1 / 30 : ℝ)).add (hp2.const_mul (1 / 6 : ℝ)) using 1
      · ext t; dsimp [G]; ring
      · ring
    have hint : IntervalIntegrable
        (fun x ↦ (1 / 30 : ℝ) * (β₁ / h + 2 * (β₂ / h ^ 2) * (x - h)) ^ 2 +
          (1 / 6 : ℝ) * (β₀ + (β₁ / h) * (x - h) + (β₂ / h ^ 2) * (x - h) ^ 2) ^ 2)
        volume h (2 * h) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [G]; simp only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, two_mul, add_sub_cancel_right]
    field_simp [hh.ne']; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := h) (c := 2 * h)
    (μ := volume)
    (f := fun x ↦ (1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 +
      (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2)
    (by
      have hc : Continuous (fun x ↦ (1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 +
          (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2) := by
        unfold spline2Cell spline2CellDeriv; fun_prop
      exact hc.intervalIntegrable _ _)
    (by
      have hc : Continuous (fun x ↦ (1 / 30 : ℝ) * (spline2CellDeriv h c x) ^ 2 +
          (1 / 6 : ℝ) * (spline2Cell h c x) ^ 2) := by
        unfold spline2Cell spline2CellDeriv; fun_prop
      exact hc.intervalIntegrable _ _)
  rw [← hsplit, hint_left, hint_right, hnorm]; ring

private lemma spline2Cell_trace_bound {h : ℝ} (hh : 0 < h) (c : EuclideanSpace ℝ (Fin 4)) :
    ‖spline2CellNormalStrainTrace c‖ ^ 2 ≤
      5 * h⁻¹ * (‖spline2CellSymmGradOp h c‖ ^ 2) := by
  have hsd : ‖spline2CellNormalStrainTrace c‖ ^ 2 = c 1 ^ 2 / 30 + c 0 ^ 2 / 12 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spline2CellNormalStrainTrace, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs, div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  have hE : ‖spline2CellSymmGradOp h c‖ ^ 2 ≥
      (h / 6) * ((c 0 + c 1 * h / 2 + c 2 * h ^ 2 / 3) ^ 2 +
        (c 1 * h + c 2 * h ^ 2) ^ 2 / 12 + (c 2 * h ^ 2) ^ 2 / 180) +
      (1 / (30 * h)) * ((c 1 * h + c 2 * h ^ 2) ^ 2 + (c 2 * h ^ 2) ^ 2 / 3) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spline2CellSymmGradOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, spline2CellSymmGradFun, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ h / 6),
      Real.sq_sqrt (by positivity : 0 ≤ 1 / (30 * h)),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 180),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hnonneg : 0 ≤
        (h / 6) * (c 0 + c 1 * h + c 2 * h ^ 2 + (c 1 * h + 2 * c 2 * h ^ 2) / 2 +
          (c 2 + c 3) * h ^ 2 / 3) ^ 2 +
        (h / 6) / 12 * (c 1 * h + 2 * c 2 * h ^ 2 + (c 2 + c 3) * h ^ 2) ^ 2 +
        (h / 6) / 180 * ((c 2 + c 3) * h ^ 2) ^ 2 +
        (1 / (30 * h)) * (c 1 * h + 2 * c 2 * h ^ 2 + (c 2 + c 3) * h ^ 2) ^ 2 +
        (1 / (30 * h)) / 3 * ((c 2 + c 3) * h ^ 2) ^ 2 := by positivity
    linarith
  let α₀ := c 0
  let α₁ := c 1 * h
  let α₂ := c 2 * h ^ 2
  have hc0 : α₀ ^ 2 ≤
      9 * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 + (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180) := by
    have hdiff : 9 * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 + (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180) - α₀ ^ 2 =
        (1 / 3 : ℝ) * (3 * α₀ + 2 * α₁ + 3 / 2 * α₂) ^ 2 +
        (1 / 5 : ℝ) * (5 * α₀ + 5 / 2 * α₁ + 3 / 2 * α₂) ^ 2 +
        (1 / 15 : ℝ) * (5 / 2 * α₁ + 3 * α₂) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 3 : ℝ) * (3 * α₀ + 2 * α₁ + 3 / 2 * α₂) ^ 2 +
        (1 / 5 : ℝ) * (5 * α₀ + 5 / 2 * α₁ + 3 / 2 * α₂) ^ 2 +
        (1 / 15 : ℝ) * (5 / 2 * α₁ + 3 * α₂) ^ 2 := by positivity
    linarith
  have hc1 : α₁ ^ 2 ≤ 4 * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3) := by
    have hdiff : 4 * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3) - α₁ ^ 2 =
        (1 / 3 : ℝ) * (3 * α₁ + 4 * α₂) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 3 : ℝ) * (3 * α₁ + 4 * α₂) ^ 2 := by positivity
    linarith
  have hpart0 : c 0 ^ 2 / 12 ≤
      (9 / 2) * h⁻¹ * ((h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 +
        (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180)) := by
    have hm := mul_le_mul_of_nonneg_left hc0 (by positivity : (0 : ℝ) ≤ (1 / 12 : ℝ))
    have heq : (1 / 12 : ℝ) * (9 * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 +
        (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180)) =
        (9 / 2) * h⁻¹ * ((h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 +
          (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180)) := by
      field_simp [hh.ne']; ring
    dsimp [α₀] at hm; linarith
  have hpart1 : c 1 ^ 2 / 30 ≤
      4 * h⁻¹ * ((1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3)) := by
    have hm := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 1 / (30 * h ^ 2))
    have heq1 : (1 / (30 * h ^ 2)) * α₁ ^ 2 = c 1 ^ 2 / 30 := by
      dsimp [α₁]; field_simp [hh.ne']
    have heq2 : (1 / (30 * h ^ 2)) * (4 * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3)) =
        4 * h⁻¹ * ((1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3)) := by
      field_simp [hh.ne']
    linarith
  have hcomb : c 1 ^ 2 / 30 + c 0 ^ 2 / 12 ≤
      5 * h⁻¹ * ((h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 +
        (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180) +
        (1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3)) := by
    have hnn1 : 0 ≤ (h / 6) * ((α₀ + α₁ / 2 + α₂ / 3) ^ 2 +
        (α₁ + α₂) ^ 2 / 12 + α₂ ^ 2 / 180) := by positivity
    have hnn2 : 0 ≤ (1 / (30 * h)) * ((α₁ + α₂) ^ 2 + α₂ ^ 2 / 3) := by positivity
    nlinarith [hh, inv_pos.mpr hh]
  rw [hsd]
  refine hcomb.trans ?_
  gcongr

private lemma spline2Cell_korn_bound :
    ∃ c_K : ℝ, 0 < c_K ∧ ∀ c : EuclideanSpace ℝ (Fin 4),
      c_K * ‖c‖ ^ 2 ≤ ‖spline2CellSymmGradOp (1 / 32) c‖ ^ 2 := by
  have hE : ∀ c : EuclideanSpace ℝ (Fin 4), ‖spline2CellSymmGradOp (1 / 32) c‖ ^ 2 =
      ((1 / 32 : ℝ) / 6) * ((c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3) ^ 2 +
        (c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2) ^ 2 / 12 + (c 2 * (1 / 32) ^ 2) ^ 2 / 180) +
      ((1 / 32 : ℝ) / 6) * ((c 0 + c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2 +
        (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2) / 2 + (c 2 + c 3) * (1 / 32) ^ 2 / 3) ^ 2 +
        (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2) ^ 2 / 12 +
        ((c 2 + c 3) * (1 / 32) ^ 2) ^ 2 / 180) +
      (1 / (30 * (1 / 32 : ℝ))) * ((c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2) ^ 2 +
        (c 2 * (1 / 32) ^ 2) ^ 2 / 3 +
        (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2) ^ 2 +
        ((c 2 + c 3) * (1 / 32) ^ 2) ^ 2 / 3) := fun c ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spline2CellSymmGradOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, spline2CellSymmGradFun, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 / 32 : ℝ) / 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / (30 * (1 / 32 : ℝ))),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 180),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hinj : ∀ c : EuclideanSpace ℝ (Fin 4),
      ‖spline2CellSymmGradOp (1 / 32) c‖ ^ 2 = 0 → c = 0 := by
    intro c hc0
    rw [hE c] at hc0
    have hsq1 : (c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2), sq_nonneg (c 2 * (1 / 32) ^ 2),
        sq_nonneg (c 0 + c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2 +
          (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2) / 2 + (c 2 + c 3) * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2),
        sq_nonneg ((c 2 + c 3) * (1 / 32) ^ 2)]
    have hsq2 : (c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 2 * (1 / 32) ^ 2),
        sq_nonneg (c 0 + c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2 +
          (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2) / 2 + (c 2 + c 3) * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2),
        sq_nonneg ((c 2 + c 3) * (1 / 32) ^ 2)]
    have hsq3 : (c 2 * (1 / 32) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2),
        sq_nonneg (c 0 + c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2 +
          (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2) / 2 + (c 2 + c 3) * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2),
        sq_nonneg ((c 2 + c 3) * (1 / 32) ^ 2)]
    have hsq4 : ((c 2 + c 3) * (1 / 32) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c 0 + c 1 * (1 / 32) / 2 + c 2 * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2), sq_nonneg (c 2 * (1 / 32) ^ 2),
        sq_nonneg (c 0 + c 1 * (1 / 32) + c 2 * (1 / 32) ^ 2 +
          (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2) / 2 + (c 2 + c 3) * (1 / 32) ^ 2 / 3),
        sq_nonneg (c 1 * (1 / 32) + 2 * c 2 * (1 / 32) ^ 2 + (c 2 + c 3) * (1 / 32) ^ 2)]
    have hc2 : c 2 = 0 := by have h := sq_eq_zero_iff.mp hsq3; linarith
    have hc3 : c 3 = 0 := by have h := sq_eq_zero_iff.mp hsq4; linarith
    have hc1 : c 1 = 0 := by have h := sq_eq_zero_iff.mp hsq2; linarith
    have hc0_val : c 0 = 0 := by have h := sq_eq_zero_iff.mp hsq1; linarith
    ext i; fin_cases i <;> simp [hc0_val, hc1, hc2, hc3]
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun c ↦ ‖spline2CellSymmGradOp (1 / 32) c‖ ^ 2
  have hf_cont : Continuous f := (spline2CellSymmGradOp (1 / 32)).continuous.norm.pow 2
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h0 : e₀ = EuclideanSpace.basisFun (Fin 4) ℝ 0 := by
      ext i; simp [e₀, EuclideanSpace.basisFun_apply]
    rw [h0]; exact (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one 0
  obtain ⟨cMin, hcMin_mem, hcMin_le⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).exists_isMinOn ⟨e₀, he₀_mem⟩
      hf_cont.continuousOn
  have hcMin_ne : cMin ≠ 0 := fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hcMin_mem
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hpos : 0 < f cMin := lt_of_le_of_ne (sq_nonneg _) fun h0 ↦ hcMin_ne (hinj cMin h0.symm)
  refine ⟨f cMin, hpos, fun c ↦ ?_⟩
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hle : f cMin ≤ f (‖c‖⁻¹ • c) := hcMin_le (show ‖c‖⁻¹ • c ∈
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne'])
    have hval : f (‖c‖⁻¹ • c) = (‖c‖ ^ 2)⁻¹ * f c := by
      dsimp [f]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow,
        inv_pow]
    rw [hval, le_inv_mul_iff₀ (sq_pos_of_pos hc_pos)] at hle
    linarith

/-- **Joint Coercivity Instantiation (`isCoercive_stokesNitscheGhostForm`)**:
on the 2-cell equal-order `k = 2` `C¹`-spline velocity space with `μ = 1`, `β = 100`,
`γ̃ = 1 / 2000`, `h = 1 / 32`, `C_tr = 5` (`4 * C_tr = 20 < 100 = β`), both the trace inverse
inequality `(htrace)` and Korn bound `(hkorn)` hold, yielding coercivity of the Nitsche + ghost
operator. -/
theorem spline2Cell_coercive :
    IsCoercive (stokesNitschePrimalForm 1 100 (1 / 32) (spline2CellSymmGradOp (1 / 32))
      spline2CellNormalStrainTrace spline2CellDirichletTrace +
      stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) (1 / 32) 2 Finset.univ
        (fun _ ↦ spline2CellJumpOp)) := by
  obtain ⟨c_K, hcK, hkorn0⟩ := spline2Cell_korn_bound
  refine isCoercive_stokesNitscheGhostForm 2 (Finset.univ : Finset (Fin 1))
    (spline2CellSymmGradOp (1 / 32)) spline2CellNormalStrainTrace spline2CellDirichletTrace
    (fun _ ↦ spline2CellJumpOp) one_pos (by norm_num) (by norm_num) (C_tr := 5) (by norm_num)
    hcK (by norm_num) ?_ ?_
  · intro u
    have htr := spline2Cell_trace_bound (by norm_num : (0 : ℝ) < 1 / 32) u
    have hgn : 0 ≤ (1 : ℝ)⁻¹ * stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) (1 / 32) 2
        Finset.univ (fun _ ↦ spline2CellJumpOp) u u :=
      mul_nonneg (by norm_num) (stokesGhostPenaltyForm_self_nonneg zero_le_one (by norm_num)
        (by norm_num) 2 _ _ u)
    have hmul : 0 ≤ 5 * (1 / 32 : ℝ)⁻¹ := by norm_num
    nlinarith
  · intro u
    have hT : 0 ≤ (1 / 32 : ℝ)⁻¹ * ‖spline2CellDirichletTrace u‖ ^ 2 := by positivity
    have hgn : 0 ≤ (1 : ℝ)⁻¹ * stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) (1 / 32) 2
        Finset.univ (fun _ ↦ spline2CellJumpOp) u u :=
      mul_nonneg (by norm_num) (stokesGhostPenaltyForm_self_nonneg zero_le_one (by norm_num)
        (by norm_num) 2 _ _ u)
    linarith [hkorn0 u]

/-- Coordinate-space evaluation map underlying `spline2CellCouplingForm`. -/
def spline2CellCouplingFun (h : ℝ) (d c : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let b₀ := d 0 + d 1 * h + d 2 * h ^ 2
  let b₁ := (d 1 + 2 * d 2 * h) * h
  let b₂ := (d 2 + d 3) * h ^ 2
  ((-1 / 6 : ℝ) * (
    (c 1 * h) * (d 0 + d 1 * h / 2 + d 2 * h ^ 2 / 3) +
    2 * (c 2 * h ^ 2) * (d 0 / 2 + d 1 * h / 3 + d 2 * h ^ 2 / 4) +
    ((c 1 + 2 * c 2 * h) * h) * (b₀ + b₁ / 2 + b₂ / 3) +
    2 * ((c 2 + c 3) * h ^ 2) * (b₀ / 2 + b₁ / 3 + b₂ / 4)))

/-- Exact `L²((0, 2 h) × (0, 1))` pressure–velocity divergence coupling form
`b_h(d, c) = -(1 / 6) ∫_0^{2h} p^h(d)(x) (u₀^h(c))'(x) dx` for 2-cell `C¹` splines. -/
def spline2CellCouplingForm (h : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ LinearMap.toContinuousLinearMap
        { toFun := fun c ↦ spline2CellCouplingFun h d c
          map_add' := fun c₁ c₂ ↦ by simp [spline2CellCouplingFun]; ring
          map_smul' := fun r c ↦ by simp [spline2CellCouplingFun]; ring }
      map_add' := fun d₁ d₂ ↦ by ext c; simp [spline2CellCouplingFun]; ring
      map_smul' := fun r d ↦ by ext c; simp [spline2CellCouplingFun]; ring }

/-- Evaluation formula verifying `spline2CellCouplingForm h d c` equals the exact `intervalIntegral`
`-(1 / 6) ∫ x in 0..(2 h), spline2Cell h d x * spline2CellDeriv h c x`. -/
theorem spline2CellCouplingForm_eq_integral {h : ℝ} (hh : 0 < h)
    (d c : EuclideanSpace ℝ (Fin 4)) :
    spline2CellCouplingForm h d c =
      -(1 / 6 : ℝ) * ∫ x in (0 : ℝ)..(2 * h), spline2Cell h d x * spline2CellDeriv h c x := by
  have hint_left : ∫ x in (0 : ℝ)..h, spline2Cell h d x * spline2CellDeriv h c x =
      (c 1 * h) * (d 0 + d 1 * h / 2 + d 2 * h ^ 2 / 3) +
        2 * (c 2 * h ^ 2) * (d 0 / 2 + d 1 * h / 3 + d 2 * h ^ 2 / 4) := by
    let F : ℝ → ℝ := fun x ↦
      c 1 * (d 0 * x + d 1 * x ^ 2 / 2 + d 2 * x ^ 3 / 3) +
      2 * c 2 * (d 0 * x ^ 2 / 2 + d 1 * x ^ 3 / 3 + d 2 * x ^ 4 / 4)
    have hcongr : Set.EqOn (fun x ↦ spline2Cell h d x * spline2CellDeriv h c x)
        (fun x ↦ (d 0 + d 1 * x + d 2 * x ^ 2) * (c 1 + 2 * c 2 * x)) (Set.uIcc 0 h) := by
      intro x hx; rw [Set.uIcc_of_le hh.le, Set.mem_Icc] at hx
      simp [spline2Cell, spline2CellDeriv, max_eq_left (sub_nonpos.mpr hx.2)]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ Set.uIcc 0 h,
        HasDerivAt F ((d 0 + d 1 * x + d 2 * x ^ 2) * (c 1 + 2 * c 2 * x)) x := fun x _ ↦ by
      have hp1 := ((hasDerivAt_term (d 0) 1 x).add (hasDerivAt_term (d 1 / 2) 2 x)).add
        (hasDerivAt_term (d 2 / 3) 3 x)
      have hp2 := ((hasDerivAt_term (d 0 / 2) 2 x).add (hasDerivAt_term (d 1 / 3) 3 x)).add
        (hasDerivAt_term (d 2 / 4) 4 x)
      convert (hp1.const_mul (c 1)).add (hp2.const_mul (2 * c 2)) using 1
      · ext t; dsimp [F]; ring
      · ring
    have hint : IntervalIntegrable
        (fun x ↦ (d 0 + d 1 * x + d 2 * x ^ 2) * (c 1 + 2 * c 2 * x)) volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]; ring
  have hint_right : ∫ x in h..(2 * h), spline2Cell h d x * spline2CellDeriv h c x =
      let b₀ := d 0 + d 1 * h + d 2 * h ^ 2
      let b₁ := (d 1 + 2 * d 2 * h) * h
      let b₂ := (d 2 + d 3) * h ^ 2
      ((c 1 + 2 * c 2 * h) * h) * (b₀ + b₁ / 2 + b₂ / 3) +
        2 * ((c 2 + c 3) * h ^ 2) * (b₀ / 2 + b₁ / 3 + b₂ / 4) := by
    let b₀ := d 0 + d 1 * h + d 2 * h ^ 2
    let b₁ := (d 1 + 2 * d 2 * h) * h
    let b₂ := (d 2 + d 3) * h ^ 2
    let a₁ := c 1 + 2 * c 2 * h
    let a₂ := 2 * (c 2 + c 3)
    let G : ℝ → ℝ := fun t ↦
      a₁ * (b₀ * t + (b₁ / h) * t ^ 2 / 2 + (b₂ / h ^ 2) * t ^ 3 / 3) +
      a₂ * (b₀ * t ^ 2 / 2 + (b₁ / h) * t ^ 3 / 3 + (b₂ / h ^ 2) * t ^ 4 / 4)
    have hcongr : Set.EqOn (fun x ↦ spline2Cell h d x * spline2CellDeriv h c x)
        (fun x ↦ (b₀ + (b₁ / h) * (x - h) + (b₂ / h ^ 2) * (x - h) ^ 2) *
          (a₁ + a₂ * (x - h))) (Set.uIcc h (2 * h)) := by
      intro x hx; rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
      have hmax : max 0 (x - h) = x - h := max_eq_right (sub_nonneg.mpr hx.1)
      simp only [spline2Cell, spline2CellDeriv, hmax, b₀, b₁, b₂, a₁, a₂]
      field_simp [hh.ne']; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ Set.uIcc h (2 * h), HasDerivAt (fun t ↦ G (t - h))
        ((b₀ + (b₁ / h) * (x - h) + (b₂ / h ^ 2) * (x - h) ^ 2) * (a₁ + a₂ * (x - h))) x := by
      intro x _
      have hp1 := ((hasDerivAt_sub_term h b₀ 1 x).add
        (hasDerivAt_sub_term h (b₁ / h / 2) 2 x)).add
        (hasDerivAt_sub_term h (b₂ / h ^ 2 / 3) 3 x)
      have hp2 := ((hasDerivAt_sub_term h (b₀ / 2) 2 x).add
        (hasDerivAt_sub_term h (b₁ / h / 3) 3 x)).add
        (hasDerivAt_sub_term h (b₂ / h ^ 2 / 4) 4 x)
      convert (hp1.const_mul a₁).add (hp2.const_mul a₂) using 1
      · ext t; dsimp [G]; ring
      · ring
    have hint : IntervalIntegrable (fun x ↦
        (b₀ + (b₁ / h) * (x - h) + (b₂ / h ^ 2) * (x - h) ^ 2) * (a₁ + a₂ * (x - h)))
        volume h (2 * h) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [G, a₁, a₂]; simp only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, two_mul, add_sub_cancel_right]
    field_simp [hh.ne']; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := h) (c := 2 * h)
    (μ := volume) (f := fun x ↦ spline2Cell h d x * spline2CellDeriv h c x)
    (by have hc : Continuous (fun x ↦ spline2Cell h d x * spline2CellDeriv h c x) := by
          unfold spline2Cell spline2CellDeriv; fun_prop
        exact hc.intervalIntegrable _ _)
    (by have hc : Continuous (fun x ↦ spline2Cell h d x * spline2CellDeriv h c x) := by
          unfold spline2Cell spline2CellDeriv; fun_prop
        exact hc.intervalIntegrable _ _)
  change spline2CellCouplingFun h d c = _
  rw [← hsplit, hint_left, hint_right, spline2CellCouplingFun]
  ring

/-- Explicit nonzero spurious mode `q_sp(x) = -1 + 5 (x / h) - 4 (x / h)² + 8 (x / h - 1)_+²`
lying in `ker(spline2CellCouplingForm h)`. -/
def spline2CellSpuriousMode (h : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-1, 5 / h, -4 / h ^ 2, 8 / h ^ 2]

/-- `spline2CellSpuriousMode h` is nonzero and annihilates `spline2CellCouplingForm h`, proving
that the unstabilized (`γ = 0`) mixed operator has a nontrivial nullspace. -/
theorem spline2Cell_unstabilized_singular :
    let h : ℝ := 1 / 32
    let a_h := stokesNitschePrimalForm 1 100 h (spline2CellSymmGradOp h)
      spline2CellNormalStrainTrace spline2CellDirichletTrace +
      stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) h 2 Finset.univ
        (fun _ ↦ spline2CellJumpOp)
    let b_h := spline2CellCouplingForm h
    let s_zero := stokesSkeletonPenaltyForm (ιs := Fin 1) 1 0 h 2 Finset.univ
      (fun _ ↦ spline2CellJumpOp)
    let p_sp := spline2CellSpuriousMode h
    p_sp ≠ 0 ∧ p_sp ∈ b_h.ker ∧
      stokesStabilizedMixedForm a_h b_h s_zero (WithLp.toLp 2 (0, p_sp)) = 0 := by
  intro h a_h b_h s_zero p_sp
  have hp_ne : p_sp ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0
    simp [p_sp, spline2CellSpuriousMode] at h0'
  have hp_ker : p_sp ∈ b_h.ker := by
    rw [LinearMap.mem_ker, coe_coe]
    ext c
    change spline2CellCouplingFun h p_sp c = 0
    simp only [spline2CellCouplingFun, p_sp, spline2CellSpuriousMode, PiLp.toLp_apply,
      Matrix.cons_val_zero]
    norm_num [h]
    ring
  have hs0 : s_zero = 0 := by
    ext p q
    simp [s_zero, stokesSkeletonPenaltyForm_apply]
  refine ⟨hp_ne, hp_ker, ?_⟩
  ext y
  rw [stokesStabilizedMixedForm_apply, zero_apply]
  have hfst : (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), p_sp)).fst = 0 := rfl
  have hsnd : (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), p_sp)).snd = p_sp := rfl
  rw [hfst, hsnd, map_zero, zero_apply, zero_add]
  have hbp : b_h p_sp = 0 := hp_ker
  rw [hbp, zero_apply, zero_add, hs0, zero_apply, zero_apply, sub_zero]
  exact map_zero (b_h y.snd)

/-- **Equal-Order Spline Stabilization Witness**:
for `μ = 1`, `β = 100`, `γ = 1 / 20`, `γ̃ = 1 / 2000`, `h = 1 / 32`, and `k = 2`,
`existsUnique_stokesStabilizedMixed_of_disjoint_ker` applies because the skeleton penalty
eliminates the spurious pressure mode (`b_h.ker ⊓ s_skel.ker = ⊥`). -/
theorem spline2Cell_stabilized_existsUnique
    (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    (g : StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) :
    let h : ℝ := 1 / 32
    let a_h := stokesNitschePrimalForm 1 100 h (spline2CellSymmGradOp h)
      spline2CellNormalStrainTrace spline2CellDirichletTrace +
      stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) h 2 Finset.univ
        (fun _ ↦ spline2CellJumpOp)
    let b_h := spline2CellCouplingForm h
    let s_skel := stokesSkeletonPenaltyForm (ιs := Fin 1) 1 (1 / 20) h 2 Finset.univ
      (fun _ ↦ spline2CellJumpOp)
    b_h.ker ⊓ s_skel.ker = ⊥ ∧
      ∃! up : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
        (∀ v, a_h up.1 v + b_h up.2 v = l v) ∧
        (∀ q, b_h q up.1 - s_skel up.2 q = -g q) := by
  intro h a_h b_h s_skel
  obtain ⟨α, hα, ha_coer⟩ := spline2Cell_coercive
  have ha_coer' : ∀ u, α * ‖u‖ ^ 2 ≤ a_h u u := fun u ↦ by
    have hu := ha_coer u
    simpa only [sq, mul_assoc] using hu
  have ha_sym : ∀ u v, a_h u v = a_h v u := fun u v ↦ by
    simp only [a_h, add_apply, stokesNitschePrimalForm_symm, stokesGhostPenaltyForm_symm]
  have hs_sym : ∀ p q, s_skel p q = s_skel q p := fun p q ↦
    stokesSkeletonPenaltyForm_symm _ _ _ _ _ _ p q
  have hs_psd : ∀ p, 0 ≤ s_skel p p := fun p ↦
    stokesSkeletonPenaltyForm_self_nonneg one_pos (by norm_num) (by norm_num) _ _ _ p
  have hdisj : b_h.ker ⊓ s_skel.ker = ⊥ := by
    rw [eq_bot_iff]
    intro p ⟨hpb, hps⟩
    have hp3 : p 3 = 0 := by
      have hj := (mem_ker_stokesSkeletonPenaltyForm_iff one_pos (by norm_num) (by norm_num) 2
        (Finset.univ : Finset (Fin 1)) (fun _ ↦ spline2CellJumpOp) p).mp hps 0 (Finset.mem_univ 0)
      change 2 * p 3 = 0 at hj
      linarith
    have htest : ∀ c, spline2CellCouplingFun h p c = 0 := fun c ↦ by
      have h0 : b_h p = 0 := hpb
      simpa [b_h, spline2CellCouplingForm] using congr($h0 c)
    have h1 := htest (EuclideanSpace.single 1 1)
    have h2 := htest (EuclideanSpace.single 2 1)
    have h3 := htest (EuclideanSpace.single 3 1)
    simp only [spline2CellCouplingFun] at h1 h2 h3
    rw [hp3] at h1 h2 h3
    norm_num [h] at h1 h2 h3
    have hp2 : p 2 = 0 := by linarith
    have hp1 : p 1 = 0 := by linarith
    have hp0 : p 0 = 0 := by linarith
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [hp0, hp1, hp2, hp3]
  exact ⟨hdisj, existsUnique_stokesStabilizedMixed_of_disjoint_ker ha_sym hα ha_coer'
    hs_sym hs_psd hdisj l g⟩

/-- **Nitsche Penalty Threshold Sharpness**: setting `β = 0` (and `γ̃ = 0`) violates coercivity of
`stokesNitschePrimalForm` on the 2-cell `C¹`-spline space (`a(c, c) < 0` at a concrete vector). -/
theorem not_isCoercive_nitscheZeroPenalty_witness :
    ¬ IsCoercive (stokesNitschePrimalForm 1 0 (1 / 32) (spline2CellSymmGradOp (1 / 32))
      spline2CellNormalStrainTrace spline2CellDirichletTrace) := by
  intro ⟨α, hα, hcoer⟩
  let c : EuclideanSpace ℝ (Fin 4) := !₂[10, -32, 512, 0]
  have hdiag : stokesNitschePrimalForm 1 0 (1 / 32) (spline2CellSymmGradOp (1 / 32))
      spline2CellNormalStrainTrace spline2CellDirichletTrace c c < 0 := by
    rw [stokesNitschePrimalForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mul_zero, zero_div, zero_mul, add_zero]
    have hEc : ‖spline2CellSymmGradOp (1 / 32) c‖ ^ 2 < 6 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [spline2CellSymmGradOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, spline2CellSymmGradFun, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.norm_eq_abs, sq_abs,
        mul_pow, div_pow, c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 32 / 6),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / (30 * (1 / 32))),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 180),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hST : ⟪spline2CellNormalStrainTrace c, spline2CellDirichletTrace c⟫_ℝ = 32 / 3 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, spline2CellNormalStrainTrace,
        spline2CellDirichletTrace, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, c]
      have h30 : Real.sqrt 30 * Real.sqrt 30 = 30 := Real.mul_self_sqrt (by norm_num)
      calc (10 / Real.sqrt 30) * (-(-32 : ℝ) / Real.sqrt 30) + 0 * (-10 / Real.sqrt 12)
          = 320 / (Real.sqrt 30 * Real.sqrt 30) := by ring
        _ = 32 / 3 := by rw [h30]; norm_num
    linarith
  have hnonneg : 0 ≤ stokesNitschePrimalForm 1 0 (1 / 32) (spline2CellSymmGradOp (1 / 32))
      spline2CellNormalStrainTrace spline2CellDirichletTrace c c :=
    (by positivity : 0 ≤ α * ‖c‖ * ‖c‖).trans (hcoer c)
  linarith

end SplineTwoCellWitness

end Papers.arxiv_2106_12347.StabilizedStokes

