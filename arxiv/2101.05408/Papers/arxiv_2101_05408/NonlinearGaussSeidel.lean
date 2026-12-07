module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ed Bueler, "The full approximation storage
   multigrid scheme: A 1D finite element example", arXiv:2101.05408 (v3),
   https://arxiv.org/abs/2101.05408. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05408.FiniteElement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Gauss–Seidel (Gauss–Seidel–Newton) Smoother

Formalizes Section 3 of Ed Bueler, *The full approximation storage multigrid scheme: A 1D finite
element example* (`arXiv:2101.05408v3`):

1. **Scalar nodal subproblem & derivative**: at interior node `p : Fin N`, the scalar residual
   `φ(c) = r^h(w^h + c ψ_p)[ψ_p]`, its explicit algebraic expansion
   `φ(c) = ℓ^h[ψ_p] - ((K_N w)[p] + (2/h) c) + h λ exp(w[p] + c)`, and its derivative
   `φ'(c) = -2/h + h λ exp(w[p] + c)`.
2. **Strict monotonicity and unique solvability for `λ ≤ 0`**: when `λ ≤ 0`, `φ'(c) < 0`
   everywhere so `φ` is strictly decreasing, injective, and admits a unique real root `φ(c) = 0`.
3. **Scalar Newton iteration and forward/backward NGS sweeps**: undamped Newton updates from
   `c₀ = 0` (exact in one step for the linear problem `λ = 0`), nodal point update
   `w^h ← w^h + c ψ_p` with explicit coordinate formula, forward sweep `p = 0, …, N - 1`,
   backward sweep `p = N - 1, …, 0`, and multi-sweep smoothing operators.
4. **Exact solution fixed-point invariance**: any exact discrete finite element solution
   (`r^h(u^h) = 0`) with nonvanishing nodal derivative `φ'_p(0) ≠ 0` (automatic for `λ ≤ 0`) is
   fixed by every Newton step, nodal update, forward sweep, and backward sweep.

## Main declarations

* `Papers.«arxiv-2101.05408».ngsScalarPhi`,
  `Papers.«arxiv-2101.05408».ngsScalarPhi_eq`,
  `Papers.«arxiv-2101.05408».ngsScalarPhiDeriv`,
  `Papers.«arxiv-2101.05408».hasDerivAt_ngsScalarPhi`,
  `Papers.«arxiv-2101.05408».ngsScalarPhiDeriv_neg_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».strictAnti_ngsScalarPhi_of_lam_nonpos`,
  `Papers.«arxiv-2101.05408».existsUnique_ngsScalarPhi_eq_zero_of_lam_nonpos`.
* `Papers.«arxiv-2101.05408».ngsNewtonStep`,
  `Papers.«arxiv-2101.05408».ngsScalarPhiDeriv_mul_ngsNewtonStep_sub`,
  `Papers.«arxiv-2101.05408».ngsNewtonStep_eq_self_of_phi_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsScalarPhi_ngsNewtonStep_zero`,
  `Papers.«arxiv-2101.05408».ngsNewtonIter`,
  `Papers.«arxiv-2101.05408».ngsPointUpdate`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_ngsPointUpdate`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_ngsPointUpdate_self`,
  `Papers.«arxiv-2101.05408».coordEquiv_symm_ngsPointUpdate_of_ne`,
  `Papers.«arxiv-2101.05408».ngsSweepForward`,
  `Papers.«arxiv-2101.05408».ngsSweepBackward`,
  `Papers.«arxiv-2101.05408».ngsSmoothForward`,
  `Papers.«arxiv-2101.05408».ngsSmoothBackward`.
* `Papers.«arxiv-2101.05408».ngsNewtonIter_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsPointUpdate_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsSweepForward_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsSweepBackward_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsSmoothForward_of_feResidual_eq_zero`,
  `Papers.«arxiv-2101.05408».ngsSmoothBackward_of_feResidual_eq_zero`,
  and their unconditional `λ ≤ 0` corollaries `*_of_lam_nonpos`.

## Source correspondence

* `fas.tex` (`arXiv:2101.05408v3`):
  * Section 3 (`\label{sec:ngs}`), Eqs. `\label{ngspointproblem}`, `\label{ngspointupdate}`,
    `\label{ngsnewton}`, and pseudocode `\textsc{ngssweep}` / `\textsc{ngssweep-back}`:
    `ngsScalarPhi`, `ngsScalarPhi_eq`, `ngsScalarPhiDeriv`, `hasDerivAt_ngsScalarPhi`,
    `existsUnique_ngsScalarPhi_eq_zero_of_lam_nonpos`, `ngsNewtonStep`,
    `ngsScalarPhi_ngsNewtonStep_zero`, `ngsNewtonIter`, `ngsPointUpdate`,
    `coordEquiv_symm_ngsPointUpdate`, `ngsSweepForward`, `ngsSweepBackward`,
    `ngsSmoothForward`, `ngsSmoothBackward`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Papers.arxiv_2101_05408

/-! ### Scalar Nodal Subproblem `φ(c)` and Derivative `φ'(c)` -/

/-- Scalar nodal nonlinear Gauss–Seidel residual `φ(c) = r^h(w^h + c ψ_p)[ψ_p]` at interior
node `p : Fin N`. -/
def ngsScalarPhi (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) : ℝ :=
  feResidual N lam ell (w + c • unitP1Basis N p) (unitP1Basis N p)

/-- Definitional unfolding of `ngsScalarPhi`. -/
theorem ngsScalarPhi_def (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsScalarPhi N lam ell w p c =
      feResidual N lam ell (w + c • unitP1Basis N p) (unitP1Basis N p) := rfl

private lemma coordEquiv_symm_unitP1Basis (N : ℕ) (p : Fin N) :
    (unitP1CoordEquiv N).symm (unitP1Basis N p) = Pi.single p 1 := by
  apply (unitP1CoordEquiv N).injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  rw [coe_unitP1CoordEquiv_apply, coe_unitP1Basis_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Pi.single_eq_of_ne hqp]
  · exact fun hp ↦ absurd (Finset.mem_univ p) hp

/-- Explicit algebraic expansion of the scalar nodal residual:
`φ(c) = ℓ^h[ψ_p] - ((K_N w)[p] + (2/h) c) + h λ exp(w[p] + c)`. -/
theorem ngsScalarPhi_eq (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsScalarPhi N lam ell w p c =
      ell (unitP1Basis N p) -
        ((Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p +
          2 * ((N : ℝ) + 1) * c) +
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c) := by
  rw [ngsScalarPhi_def, feResidual_apply_basis]
  have hcoord : (unitP1CoordEquiv N).symm (w + c • unitP1Basis N p) =
      (unitP1CoordEquiv N).symm w + c • Pi.single p 1 := by
    rw [map_add, map_smul, coordEquiv_symm_unitP1Basis]
  rw [hcoord, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul, mul_one,
    Matrix.poissonP1Stiffness_apply, Matrix.poissonTridiag_apply]
  simp only [↓reduceIte]
  ring

/-- Exact derivative `φ'(c) = -2/h + h λ exp(w[p] + c)` of the scalar nodal residual `φ(c)`. -/
def ngsScalarPhiDeriv (N : ℕ) (lam : ℝ) (w : unitP1Submodule N) (p : Fin N) (c : ℝ) : ℝ :=
  -2 * ((N : ℝ) + 1) + meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c)

/-- Definitional unfolding of `ngsScalarPhiDeriv`. -/
theorem ngsScalarPhiDeriv_def (N : ℕ) (lam : ℝ) (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsScalarPhiDeriv N lam w p c =
      -2 * ((N : ℝ) + 1) + meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c) := rfl

/-- Differentiability of `ngsScalarPhi` with derivative `ngsScalarPhiDeriv` at every `c : ℝ`. -/
theorem hasDerivAt_ngsScalarPhi (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    HasDerivAt (ngsScalarPhi N lam ell w p) (ngsScalarPhiDeriv N lam w p c) c := by
  have heq : ngsScalarPhi N lam ell w p = fun t ↦
      ell (unitP1Basis N p) -
        ((Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p +
          2 * ((N : ℝ) + 1) * t) +
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + t) :=
    funext (ngsScalarPhi_eq N lam ell w p)
  rw [heq, ngsScalarPhiDeriv_def]
  have hd_lin : HasDerivAt
      (fun t ↦ ell (unitP1Basis N p) -
        ((Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p +
          2 * ((N : ℝ) + 1) * t))
      (-(2 * ((N : ℝ) + 1) * 1)) c := by
    simpa using (((hasDerivAt_id' c).const_mul (2 * ((N : ℝ) + 1))).const_add _).const_sub _
  have hd_exp : HasDerivAt
      (fun t ↦ meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + t))
      (meshStep N * lam * (Real.exp ((unitP1CoordEquiv N).symm w p + c) * 1)) c := by
    simpa using (((hasDerivAt_id' c).const_add ((unitP1CoordEquiv N).symm w p)).exp).const_mul
      (meshStep N * lam)
  convert hd_lin.add hd_exp using 1
  ring

/-- When `λ ≤ 0`, the derivative `φ'(c)` is strictly negative everywhere, so the Newton denominator
never vanishes. -/
theorem ngsScalarPhiDeriv_neg_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsScalarPhiDeriv N lam w p c < 0 := by
  rw [ngsScalarPhiDeriv_def]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (meshStep_pos N).le hlam)
      (Real.exp_pos _).le
  linarith

/-- When `λ ≤ 0`, `ngsScalarPhi` is strictly antitone (strictly decreasing) on `ℝ`. -/
theorem strictAnti_ngsScalarPhi_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (w : unitP1Submodule N) (p : Fin N) :
    StrictAnti (ngsScalarPhi N lam ell w p) := by
  intro c₁ c₂ hc
  rw [ngsScalarPhi_eq, ngsScalarPhi_eq]
  have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  have hlin : 2 * ((N : ℝ) + 1) * c₁ < 2 * ((N : ℝ) + 1) * c₂ := mul_lt_mul_of_pos_left hc hpos
  have hexp : Real.exp ((unitP1CoordEquiv N).symm w p + c₁) ≤
      Real.exp ((unitP1CoordEquiv N).symm w p + c₂) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcoeff : meshStep N * lam ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (meshStep_pos N).le hlam
  have hnonlin : meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c₂) ≤
      meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + c₁) :=
    mul_le_mul_of_nonpos_left hexp hcoeff
  linarith

/-- When `λ ≤ 0`, the scalar nodal residual `φ` admits a unique real root `φ(c) = 0`. -/
theorem existsUnique_ngsScalarPhi_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (w : unitP1Submodule N) (p : Fin N) :
    ∃! c : ℝ, ngsScalarPhi N lam ell w p c = 0 := by
  have hK : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  have hcoeff : meshStep N * lam ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (meshStep_pos N).le hlam
  let a : ℝ := min 0 (ngsScalarPhi N lam ell w p 0 / (2 * ((N : ℝ) + 1)))
  let b : ℝ := max 0
    ((ell (unitP1Basis N p) -
      (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p) /
      (2 * ((N : ℝ) + 1)))
  have ha_nonpos : a ≤ 0 := min_le_left _ _
  have hb_nonneg : 0 ≤ b := le_max_left _ _
  have hab : a ≤ b := ha_nonpos.trans hb_nonneg
  have hfa : 0 ≤ ngsScalarPhi N lam ell w p a := by
    have ha_le : a ≤ ngsScalarPhi N lam ell w p 0 / (2 * ((N : ℝ) + 1)) := min_le_right _ _
    have hKa : 2 * ((N : ℝ) + 1) * a ≤ ngsScalarPhi N lam ell w p 0 :=
      calc
        2 * ((N : ℝ) + 1) * a
          ≤ 2 * ((N : ℝ) + 1) * (ngsScalarPhi N lam ell w p 0 / (2 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left ha_le hK.le
        _ = ngsScalarPhi N lam ell w p 0 := mul_div_cancel₀ _ hK.ne'
    have hexp_a : Real.exp ((unitP1CoordEquiv N).symm w p + a) ≤
        Real.exp ((unitP1CoordEquiv N).symm w p) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnl_a : meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p) ≤
        meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + a) :=
      mul_le_mul_of_nonpos_left hexp_a hcoeff
    have hphi_a := ngsScalarPhi_eq N lam ell w p a
    have hphi_0 := ngsScalarPhi_eq N lam ell w p 0
    simp only [mul_zero, add_zero] at hphi_0
    linarith
  have hfb : ngsScalarPhi N lam ell w p b ≤ 0 := by
    have hb_ge :
        (ell (unitP1Basis N p) -
          (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p) /
          (2 * ((N : ℝ) + 1)) ≤ b := le_max_right _ _
    have hKb :
        ell (unitP1Basis N p) -
          (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p ≤
          2 * ((N : ℝ) + 1) * b :=
      calc
        ell (unitP1Basis N p) -
            (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p
          = 2 * ((N : ℝ) + 1) *
              ((ell (unitP1Basis N p) -
                (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm w) p) /
                (2 * ((N : ℝ) + 1))) := (mul_div_cancel₀ _ hK.ne').symm
        _ ≤ 2 * ((N : ℝ) + 1) * b := mul_le_mul_of_nonneg_left hb_ge hK.le
    have hnl_b : meshStep N * lam * Real.exp ((unitP1CoordEquiv N).symm w p + b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (Real.exp_pos _).le
    have hphi_b := ngsScalarPhi_eq N lam ell w p b
    linarith
  have hcont : Continuous (ngsScalarPhi N lam ell w p) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ngsScalarPhi N lam ell w p t).continuousAt
  have hmem : (0 : ℝ) ∈ Set.image (ngsScalarPhi N lam ell w p) (Set.Icc a b) :=
    intermediate_value_Icc' hab hcont.continuousOn ⟨hfb, hfa⟩
  rcases hmem with ⟨c, _, hc⟩
  exact ⟨c, hc, fun c' hc' ↦
    (strictAnti_ngsScalarPhi_of_lam_nonpos hlam ell w p).injective (hc'.trans hc.symm)⟩

/-! ### Newton Iteration, Nodal Update, and Forward/Backward NGS Sweeps -/

/-- Single scalar Newton step `c ↦ c - φ(c) / φ'(c)` for the nodal subproblem at `p`. -/
def ngsNewtonStep (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) : ℝ :=
  c - ngsScalarPhi N lam ell w p c / ngsScalarPhiDeriv N lam w p c

/-- Definitional unfolding of `ngsNewtonStep`. -/
theorem ngsNewtonStep_def (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsNewtonStep N lam ell w p c =
      c - ngsScalarPhi N lam ell w p c / ngsScalarPhiDeriv N lam w p c := rfl

/-- Exact linear Newton step equation `φ'(c) (c' - c) = -φ(c)` whenever `φ'(c) ≠ 0`. -/
theorem ngsScalarPhiDeriv_mul_ngsNewtonStep_sub (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (w : unitP1Submodule N) (p : Fin N) (c : ℝ)
    (hderiv : ngsScalarPhiDeriv N lam w p c ≠ 0) :
    ngsScalarPhiDeriv N lam w p c * (ngsNewtonStep N lam ell w p c - c) =
      -ngsScalarPhi N lam ell w p c := by
  rw [ngsNewtonStep_def]
  have hsub : c - ngsScalarPhi N lam ell w p c / ngsScalarPhiDeriv N lam w p c - c =
      -(ngsScalarPhi N lam ell w p c / ngsScalarPhiDeriv N lam w p c) := by ring
  rw [hsub, mul_neg, mul_div_cancel₀ _ hderiv]

/-- If `φ(c) = 0` and `φ'(c) ≠ 0`, then the scalar Newton step leaves `c` fixed. -/
theorem ngsNewtonStep_eq_self_of_phi_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {w : unitP1Submodule N} {p : Fin N} {c : ℝ}
    (hphi : ngsScalarPhi N lam ell w p c = 0)
    (hderiv : ngsScalarPhiDeriv N lam w p c ≠ 0) :
    ngsNewtonStep N lam ell w p c = c := by
  have hq : ngsScalarPhi N lam ell w p c / ngsScalarPhiDeriv N lam w p c = 0 :=
    (div_eq_iff hderiv).mpr (by rw [hphi, zero_mul])
  rw [ngsNewtonStep_def, hq, sub_zero]

/-- For the linear problem `λ = 0`, one scalar Newton step finds the exact nodal root
`φ(c') = 0` from any starting value `c`. -/
theorem ngsScalarPhi_ngsNewtonStep_zero (N : ℕ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (c : ℝ) :
    ngsScalarPhi N 0 ell w p (ngsNewtonStep N 0 ell w p c) = 0 := by
  have hd_ne : ngsScalarPhiDeriv N 0 w p c ≠ 0 :=
    (ngsScalarPhiDeriv_neg_of_lam_nonpos (le_refl (0 : ℝ)) w p c).ne
  have hd_eq : ngsScalarPhiDeriv N 0 w p c = -2 * ((N : ℝ) + 1) := by
    rw [ngsScalarPhiDeriv_def]
    ring
  have hstep : -2 * ((N : ℝ) + 1) * (ngsNewtonStep N 0 ell w p c - c) =
      -ngsScalarPhi N 0 ell w p c := by
    rw [← hd_eq]
    exact ngsScalarPhiDeriv_mul_ngsNewtonStep_sub N 0 ell w p c hd_ne
  have hdiff :
      ngsScalarPhi N 0 ell w p (ngsNewtonStep N 0 ell w p c) - ngsScalarPhi N 0 ell w p c =
        -2 * ((N : ℝ) + 1) * (ngsNewtonStep N 0 ell w p c - c) := by
    rw [ngsScalarPhi_eq, ngsScalarPhi_eq]
    ring
  linarith

/-- `niters`-step scalar Newton sequence starting from `c₀ = 0` at interior node `p`. -/
def ngsNewtonIter (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ngsNewtonStep N lam ell w p (ngsNewtonIter N lam ell w p k)

/-- Zero-iteration Newton update equals `0`. -/
@[simp, grind =]
theorem ngsNewtonIter_zero (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) :
    ngsNewtonIter N lam ell w p 0 = 0 := rfl

/-- Recursive step relation for `ngsNewtonIter`. -/
@[simp, grind =]
theorem ngsNewtonIter_succ (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (w : unitP1Submodule N) (p : Fin N) (k : ℕ) :
    ngsNewtonIter N lam ell w p (k + 1) =
      ngsNewtonStep N lam ell w p (ngsNewtonIter N lam ell w p k) := rfl

/-- Single-node nonlinear Gauss–Seidel update `w^h ← w^h + c_{niters} ψ_p` at node `p`. -/
def ngsPointUpdate (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters : ℕ) (w : unitP1Submodule N) (p : Fin N) : unitP1Submodule N :=
  w + ngsNewtonIter N lam ell w p niters • unitP1Basis N p

/-- Definitional unfolding of `ngsPointUpdate`. -/
theorem ngsPointUpdate_def (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters : ℕ) (w : unitP1Submodule N) (p : Fin N) :
    ngsPointUpdate N lam ell niters w p =
      w + ngsNewtonIter N lam ell w p niters • unitP1Basis N p := rfl

/-- A single-node NGS update at node `p` adds `ngsNewtonIter N lam ell w p niters` to
coordinate `p`. -/
@[simp]
theorem coordEquiv_symm_ngsPointUpdate_self (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (niters : ℕ) (w : unitP1Submodule N) (p : Fin N) :
    (unitP1CoordEquiv N).symm (ngsPointUpdate N lam ell niters w p) p =
      (unitP1CoordEquiv N).symm w p + ngsNewtonIter N lam ell w p niters := by
  rw [ngsPointUpdate_def, map_add, map_smul, coordEquiv_symm_unitP1Basis, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]

/-- A single-node NGS update at node `p` leaves every other nodal coordinate `q ≠ p` unchanged. -/
theorem coordEquiv_symm_ngsPointUpdate_of_ne (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (niters : ℕ) (w : unitP1Submodule N)
    {p q : Fin N} (hqp : q ≠ p) :
    (unitP1CoordEquiv N).symm (ngsPointUpdate N lam ell niters w p) q =
      (unitP1CoordEquiv N).symm w q := by
  rw [ngsPointUpdate_def, map_add, map_smul, coordEquiv_symm_unitP1Basis, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hqp, mul_zero, add_zero]

/-- Explicit nodal coordinate action of a single-node nonlinear Gauss–Seidel update
`w^h ← w^h + c_{niters} ψ_p`: only coordinate `p` changes. -/
theorem coordEquiv_symm_ngsPointUpdate (N : ℕ) (lam : ℝ)
    (ell : Module.Dual ℝ (unitP1Submodule N)) (niters : ℕ) (w : unitP1Submodule N)
    (p q : Fin N) :
    (unitP1CoordEquiv N).symm (ngsPointUpdate N lam ell niters w p) q =
      if q = p then
        (unitP1CoordEquiv N).symm w p + ngsNewtonIter N lam ell w p niters
      else
        (unitP1CoordEquiv N).symm w q := by
  split_ifs with hqp
  · rw [hqp]
    exact coordEquiv_symm_ngsPointUpdate_self N lam ell niters w p
  · exact coordEquiv_symm_ngsPointUpdate_of_ne N lam ell niters w hqp

/-- Forward nonlinear Gauss–Seidel sweep (`\textsc{ngssweep}`) visiting interior nodes
`p = 0, 1, …, N - 1` in increasing order. -/
def ngsSweepForward (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters : ℕ) (w : unitP1Submodule N) : unitP1Submodule N :=
  (List.finRange N).foldl (ngsPointUpdate N lam ell niters) w

/-- Backward nonlinear Gauss–Seidel sweep (`\textsc{ngssweep-back}`) visiting interior nodes
`p = N - 1, …, 1, 0` in decreasing order. -/
def ngsSweepBackward (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters : ℕ) (w : unitP1Submodule N) : unitP1Submodule N :=
  (List.finRange N).reverse.foldl (ngsPointUpdate N lam ell niters) w

/-- `down` forward nonlinear Gauss–Seidel smoothing sweeps. -/
def ngsSmoothForward (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters down : ℕ) (w : unitP1Submodule N) : unitP1Submodule N :=
  (ngsSweepForward N lam ell niters)^[down] w

/-- `up` backward nonlinear Gauss–Seidel smoothing sweeps. -/
def ngsSmoothBackward (N : ℕ) (lam : ℝ) (ell : Module.Dual ℝ (unitP1Submodule N))
    (niters up : ℕ) (w : unitP1Submodule N) : unitP1Submodule N :=
  (ngsSweepBackward N lam ell niters)^[up] w

/-! ### Exact Discrete Solution Fixed-Point Invariance -/

/-- At an exact discrete FE solution (`r^h(u) = 0`), `φ(0) = 0` at every interior node `p`. -/
theorem ngsScalarPhi_zero_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (p : Fin N) :
    ngsScalarPhi N lam ell u p 0 = 0 := by
  rw [ngsScalarPhi_def, zero_smul, add_zero, hu, LinearMap.zero_apply]

/-- At an exact discrete FE solution (`r^h(u) = 0`) with nonvanishing nodal derivative
`φ'_p(0) ≠ 0`, every Newton iterate remains `0`. -/
theorem ngsNewtonIter_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (p : Fin N)
    (hderiv : ngsScalarPhiDeriv N lam u p 0 ≠ 0) (niters : ℕ) :
    ngsNewtonIter N lam ell u p niters = 0 := by
  induction niters with
  | zero => rfl
  | succ k ih =>
    rw [ngsNewtonIter_succ, ih]
    exact ngsNewtonStep_eq_self_of_phi_eq_zero
      (ngsScalarPhi_zero_of_feResidual_eq_zero hu p) hderiv

/-- For `λ ≤ 0`, every Newton iterate at an exact discrete FE solution (`r^h(u) = 0`)
remains `0`. -/
theorem ngsNewtonIter_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (p : Fin N) (niters : ℕ) :
    ngsNewtonIter N lam ell u p niters = 0 :=
  ngsNewtonIter_of_feResidual_eq_zero hu p
    (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne niters

/-- At an exact discrete FE solution (`r^h(u) = 0`) with nonvanishing nodal derivative
`φ'_p(0) ≠ 0`, every single-node NGS update at node `p` fixes `u`. -/
theorem ngsPointUpdate_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters : ℕ) (p : Fin N)
    (hderiv : ngsScalarPhiDeriv N lam u p 0 ≠ 0) :
    ngsPointUpdate N lam ell niters u p = u := by
  rw [ngsPointUpdate_def, ngsNewtonIter_of_feResidual_eq_zero hu p hderiv niters,
    zero_smul, add_zero]

/-- For `λ ≤ 0`, every single-node NGS update fixes an exact discrete FE solution
(`r^h(u) = 0`). -/
theorem ngsPointUpdate_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters : ℕ) (p : Fin N) :
    ngsPointUpdate N lam ell niters u p = u :=
  ngsPointUpdate_of_feResidual_eq_zero hu niters p
    (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne

private lemma foldl_ngsPointUpdate_fixed {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0)
    (hderiv : ∀ p : Fin N, ngsScalarPhiDeriv N lam u p 0 ≠ 0)
    (niters : ℕ) (ps : List (Fin N)) :
    ps.foldl (ngsPointUpdate N lam ell niters) u = u := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ngsPointUpdate_of_feResidual_eq_zero hu niters p (hderiv p), ih]

/-- Forward NGS sweeps fix every exact discrete FE solution (`r^h(u) = 0`) whose nodal
derivatives `φ'_p(0)` are nonvanishing. -/
theorem ngsSweepForward_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0)
    (hderiv : ∀ p : Fin N, ngsScalarPhiDeriv N lam u p 0 ≠ 0) (niters : ℕ) :
    ngsSweepForward N lam ell niters u = u :=
  foldl_ngsPointUpdate_fixed hu hderiv niters (List.finRange N)

/-- For `λ ≤ 0`, forward NGS sweeps fix every exact discrete FE solution (`r^h(u) = 0`). -/
theorem ngsSweepForward_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters : ℕ) :
    ngsSweepForward N lam ell niters u = u :=
  ngsSweepForward_of_feResidual_eq_zero hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne) niters

/-- Backward NGS sweeps fix every exact discrete FE solution (`r^h(u) = 0`) whose nodal
derivatives `φ'_p(0)` are nonvanishing. -/
theorem ngsSweepBackward_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0)
    (hderiv : ∀ p : Fin N, ngsScalarPhiDeriv N lam u p 0 ≠ 0) (niters : ℕ) :
    ngsSweepBackward N lam ell niters u = u :=
  foldl_ngsPointUpdate_fixed hu hderiv niters (List.finRange N).reverse

/-- For `λ ≤ 0`, backward NGS sweeps fix every exact discrete FE solution (`r^h(u) = 0`). -/
theorem ngsSweepBackward_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters : ℕ) :
    ngsSweepBackward N lam ell niters u = u :=
  ngsSweepBackward_of_feResidual_eq_zero hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne) niters

/-- Iterated forward NGS smoothing fixes every exact discrete FE solution (`r^h(u) = 0`) whose
nodal derivatives `φ'_p(0)` are nonvanishing. -/
theorem ngsSmoothForward_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0)
    (hderiv : ∀ p : Fin N, ngsScalarPhiDeriv N lam u p 0 ≠ 0) (niters down : ℕ) :
    ngsSmoothForward N lam ell niters down u = u :=
  Function.iterate_fixed (ngsSweepForward_of_feResidual_eq_zero hu hderiv niters) down

/-- For `λ ≤ 0`, iterated forward NGS smoothing fixes every exact discrete FE solution
(`r^h(u) = 0`). -/
theorem ngsSmoothForward_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters down : ℕ) :
    ngsSmoothForward N lam ell niters down u = u :=
  ngsSmoothForward_of_feResidual_eq_zero hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne) niters down

/-- Iterated backward NGS smoothing fixes every exact discrete FE solution (`r^h(u) = 0`) whose
nodal derivatives `φ'_p(0)` are nonvanishing. -/
theorem ngsSmoothBackward_of_feResidual_eq_zero {N : ℕ} {lam : ℝ}
    {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0)
    (hderiv : ∀ p : Fin N, ngsScalarPhiDeriv N lam u p 0 ≠ 0) (niters up : ℕ) :
    ngsSmoothBackward N lam ell niters up u = u :=
  Function.iterate_fixed (ngsSweepBackward_of_feResidual_eq_zero hu hderiv niters) up

/-- For `λ ≤ 0`, iterated backward NGS smoothing fixes every exact discrete FE solution
(`r^h(u) = 0`). -/
theorem ngsSmoothBackward_of_feResidual_eq_zero_of_lam_nonpos {N : ℕ} {lam : ℝ}
    (hlam : lam ≤ 0) {ell : Module.Dual ℝ (unitP1Submodule N)} {u : unitP1Submodule N}
    (hu : feResidual N lam ell u = 0) (niters up : ℕ) :
    ngsSmoothBackward N lam ell niters up u = u :=
  ngsSmoothBackward_of_feResidual_eq_zero hu
    (fun p ↦ (ngsScalarPhiDeriv_neg_of_lam_nonpos hlam u p 0).ne) niters up

end Papers.arxiv_2101_05408
